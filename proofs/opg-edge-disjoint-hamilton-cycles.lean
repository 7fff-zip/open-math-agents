import OMAStatements.S_opg_edge_disjoint_hamilton_cycles


namespace Thomassen.Linkers

open OMA.S_opg_edge_disjoint_hamilton_cycles

theorem neighborsOutside {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    {f : ℕ} (h : IsStronglyConnectedOfOrder T f) (v : V) (S : Finset V)
    (hv : v ∉ S) (hs : S.card < f) :
    (∃ w ∉ S, T v w) ∧ (∃ w ∉ S, T w v) := by
  have hlt : (insert v S).card < (Finset.univ : Finset V).card := by
    have hsize := h.1
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ]
    omega
  obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, not_or] at hy
  constructor
  · rcases (h.2 S hs v y hv hy.2).cases_head with eq | ⟨w, hw, _⟩
    · exact (hy.1 eq.symm).elim
    · exact ⟨w, hw.2.2, hw.1⟩
  · rcases (h.2 S hs y v hy.2 hv).cases_tail with eq | ⟨w, _, hw⟩
    · exact (hy.1 eq.symm).elim
    · exact ⟨w, hw.2.1, hw.1⟩

/-- Deleting all out-neighbors or all in-neighbors would isolate the vertex. -/
theorem minimumSemidegree {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    [DecidableRel T] {f : ℕ} (h : IsStronglyConnectedOfOrder T f)
    (hloop : ∀ v, ¬ T v v) (v : V) :
    f ≤ (Finset.univ.filter (T v)).card ∧ f ≤ (Finset.univ.filter (fun w => T w v)).card := by
  constructor
  · by_contra! hs
    obtain ⟨w, hw, hvo⟩ := (neighborsOutside h v _ (by simp [hloop v]) hs).1
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvo⟩)
  · by_contra! hs
    obtain ⟨w, hw, hvi⟩ := (neighborsOutside h v _ (by simp [hloop v]) hs).2
    exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hvi⟩)

/-- A tournament with at least 2^s vertices has a transitive subtournament of order s. -/
theorem transitiveSubset {V : Type} [DecidableEq V] (T : V → V → Prop)
    (ht : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (s : ℕ) (A : Finset V)
    (hsize : 2^s ≤ A.card) :
    ∃ p : List V, p.length = s ∧ p.Nodup ∧ (∀ x ∈ p, x ∈ A) ∧ p.Pairwise T := by
  classical
  induction s generalizing A with
  | zero => exact ⟨[], by simp⟩
  | succ s ih =>
    rw [pow_succ] at hsize
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by have := Nat.two_pow_pos s; omega : 0 < A.card)
    let B := A.erase v
    let O := B.filter (T v)
    let I := B.filter fun w => ¬T v w
    have hsum : O.card + I.card = A.card - 1 :=
      (Finset.card_filter_add_card_filter_not (s := B) (T v)).trans (Finset.card_erase_of_mem hv)
    by_cases hO : 2^s ≤ O.card
    · obtain ⟨p, hlen, hn, hm, hp⟩ := ih O hO
      have memB (x) (hx : x ∈ p) := Finset.mem_filter.mp (hm x hx)
      refine ⟨v :: p, by simp [hlen], List.nodup_cons.mpr ⟨?_, hn⟩, ?_, ?_⟩
      · intro hx
        exact (Finset.mem_erase.mp (memB v hx).1).1 rfl
      · simpa using And.intro hv (fun x hx => (Finset.mem_erase.mp (memB x hx).1).2)
      · exact List.pairwise_cons.mpr ⟨fun x hx => (memB x hx).2, hp⟩
    · obtain ⟨p, hlen, hn, hm, hp⟩ := ih I (by omega)
      have memB (x) (hx : x ∈ p) := Finset.mem_filter.mp (hm x hx)
      have hnot : v ∉ p := fun hx => (Finset.mem_erase.mp (memB v hx).1).1 rfl
      refine ⟨p ++ [v], by simp [hlen], ?_, ?_, ?_⟩
      · apply List.nodup_append.mpr
        exact ⟨hn, by simp, fun x hx y hy hxy => hnot ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact (Finset.mem_erase.mp (memB x h).1).2
        · simpa [List.mem_singleton.mp h] using hv
      · refine List.pairwise_append.mpr ⟨hp, by simp, ?_⟩
        intro x hx y hy
        have hy' : y = v := List.mem_singleton.mp hy
        subst y
        exact (ht x v (Finset.mem_erase.mp (memB x hx).1).1).mpr (memB x hx).2

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
    (loopless : ∀ v, ¬ T v v)
    (orient : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))

include loopless orient

/-- A minimum out-degree vertex has at most half the vertices as out-neighbors. -/
theorem minimumOutdegree (A : Finset V) (hA : A.Nonempty) :
    ∃ v ∈ A, 2 * (A.filter (T v)).card ≤ A.card ∧
      ∀ w ∈ A, (A.filter (T v)).card ≤ (A.filter (T w)).card := by
  let out v := (A.filter (T v)).card
  let inn v := (A.filter (fun w => T w v)).card
  obtain ⟨v, hv, hmin⟩ := A.exists_min_image out hA
  refine ⟨v, hv, ?_, hmin⟩
  change 2 * out v ≤ A.card
  by_contra! hbad
  have sumEq : ∑ x ∈ A, out x = ∑ x ∈ A, inn x := by
    simp only [out, inn, Finset.card_filter]
    exact Finset.sum_comm
  have hlt : ∀ x ∈ A, inn x < out x := by
    intro x hx
    have hdis : Disjoint (A.filter (T x)) (A.filter (fun w => T w x)) := by
      refine Finset.disjoint_left.mpr fun w hw hw' => ?_
      have h₁ := (Finset.mem_filter.mp hw).2
      have h₂ := (Finset.mem_filter.mp hw').2
      by_cases he : x = w
      · exact loopless w (he ▸ h₁)
      · exact ((orient x w he).mp h₁) h₂
    have hs : out x + inn x ≤ A.card := by
      rw [← Finset.card_union_of_disjoint hdis]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    specialize hmin x hx
    omega
  exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty hA hlt)) sumEq.symm

/-- Pulling out one minimum-outdegree vertex per round leaves at most a 2^n fraction
of the original set. Early termination occurs only with an empty uncovered set. -/
theorem greedyRounds (n : ℕ) (A : Finset V) :
    ∃ p : List V, ∃ E : Finset V,
      p.length ≤ n ∧ (p.length = n ∨ E = ∅) ∧ p.Nodup ∧ p.Pairwise T ∧
      (∀ x ∈ p, x ∈ A) ∧ (∀ y, y ∈ E ↔ y ∈ A ∧ ∀ x ∈ p, T x y) ∧
      2^n * E.card ≤ A.card := by
  induction n generalizing A with
  | zero => exact ⟨[], A, by simp⟩
  | succ n ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨[], ∅, by simp⟩
    obtain ⟨v, hv, hhalf, _⟩ := minimumOutdegree T loopless orient A hA
    let B := A.filter (T v)
    obtain ⟨p, E, hlen, hearly, hn, hp, hm, hE, hsmall⟩ := ih B
    have hB (w) (hw : w ∈ p) := Finset.mem_filter.mp (hm w hw)
    refine ⟨v :: p, E, by simp [hlen], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hearly
    · exact List.nodup_cons.mpr ⟨fun h => loopless v (hB v h).2, hn⟩
    · exact List.pairwise_cons.mpr ⟨fun x hx => (hB x hx).2, hp⟩
    · simpa using And.intro hv (fun x hx => (hB x hx).1)
    · intro y
      rw [hE]
      simp [B, and_assoc]
    · change 2 * B.card ≤ A.card at hhalf
      rw [pow_succ]
      calc 2^n * 2 * E.card = 2 * (2^n * E.card) := by ring
           _ ≤ 2 * B.card := Nat.mul_le_mul_left _ hsmall
           _ ≤ A.card := hhalf

/-- Pokrovskiy's uncovered-set estimate after the first greedy choice and n further
rounds. The out-degree bound is measured in the original set A. -/
theorem greedyDominatingSet (n : ℕ) (A : Finset V) (hA : A.Nonempty) :
    ∃ p : List V, ∃ E : Finset V, p.length ≤ n+1 ∧ (p.length = n+1 ∨ E = ∅) ∧
      p.Nodup ∧ p.Pairwise T ∧ (∀ x ∈ p, x ∈ A) ∧
      (∀ y, y ∈ E ↔ y ∈ A ∧ ∀ x ∈ p, T x y) ∧
      ∀ y ∈ E, 2^n * E.card ≤ (A.filter (T y)).card := by
  obtain ⟨v, hv, _, hmin⟩ := minimumOutdegree T loopless orient A hA
  let B := A.filter (T v)
  obtain ⟨p, E, hlen, hearly, hn, hp, hm, hE, hsmall⟩ := greedyRounds T loopless orient n B
  have hB (w) (hw : w ∈ p) := Finset.mem_filter.mp (hm w hw)
  refine ⟨v :: p, E, by simp [hlen], by simpa using hearly, ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_cons.mpr ⟨fun h => loopless v (hB v h).2, hn⟩
  · exact List.pairwise_cons.mpr ⟨fun x hx => (hB x hx).2, hp⟩
  · simpa using And.intro hv (fun x hx => (hB x hx).1)
  · intro y
    rw [hE]
    simp [B, and_assoc]
  · intro y hy
    exact hsmall.trans (hmin y (Finset.mem_filter.mp ((hE y).mp hy).1).1)

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- The first two blocks of a dominator, with exceptional and uncovered sets.
The lists are in transitive order, so the first block points to the second. -/
structure Predominator {V : Type} [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
    (S : Finset V) (m M : ℕ) where
  a : List V
  b : List V
  uncovered : Finset V
  exceptional : Finset V
  sizeA : a.length = m
  sizeB : b.length = M
  ordered : (a ++ b).Pairwise T
  members : ∀ x ∈ a ++ b, x ∈ S
  uncovered_sub : uncovered ⊆ S
  exceptional_sub : exceptional ⊆ S
  exceptional_bound : exceptional.card ≤ 8 * 2^(m+M)
  shrinks : 2^m * uncovered.card ≤ S.card
  degree : ∀ y ∈ uncovered, 0 < m → 2^(m-1) * uncovered.card ≤ (S.filter (T y)).card
  dominates : ∀ y ∈ S, y ∉ exceptional → y ∉ uncovered → y ∉ a → ∃ x ∈ a, T y x

/-- Loose-constant version of Pokrovskiy's predominator lemma. If many vertices have
small out-degree, one transitive block among them suffices. Otherwise discard those
few vertices before making the next greedy choice. -/
theorem predominatorExists {V : Type} [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
    (hloop : ∀ v, ¬ T v v) (hT : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (m M : ℕ) (S : Finset V) (hsize : 2^(m+M) ≤ S.card) : Nonempty (Predominator T S m M) := by
  classical
  induction m generalizing S with
  | zero =>
    obtain ⟨p, hlen, _, hm, hp⟩ := transitiveSubset T hT M S (by simpa using hsize)
    exact ⟨{a := [], b := p, uncovered := S, exceptional := ∅,
            sizeA := rfl, sizeB := hlen, ordered := hp, members := hm,
            uncovered_sub := le_rfl, exceptional_sub := Finset.empty_subset _,
            exceptional_bound := by simp, shrinks := by simp, degree := by simp,
            dominates := fun _ hy _ h => (h hy).elim}⟩
  | succ m ih =>
    let t := 2^(m+1+M)
    let low := S.filter fun v => (S.filter (T v)).card < 2*t
    by_cases hmany : t ≤ low.card
    · obtain ⟨p, hlen, _, hm, hp⟩ := transitiveSubset T hT (m+1+M) low hmany
      cases p with
      | nil => simp at hlen; omega
      | cons v vs =>
        let a := v :: vs.take m
        let b := vs.drop m
        have hab : a ++ b = v :: vs := by simp [a, b]
        have hlen' : vs.length = m + M := by simp at hlen; omega
        have hv := Finset.mem_filter.mp (hm v (by simp))
        refine ⟨{a := a, b := b, uncovered := ∅, exceptional := S.filter (T v),
                 sizeA := by simp [a, hlen'], sizeB := by simp [b, hlen'],
                 ordered := by rwa [hab], members := ?_, uncovered_sub := Finset.empty_subset _,
                 exceptional_sub := Finset.filter_subset _ _, exceptional_bound := ?_,
                 shrinks := by simp, degree := by simp, dominates := ?_}⟩
        · rw [hab]
          exact fun x hx => (Finset.mem_filter.mp (hm x hx)).1
        · change (S.filter (T v)).card ≤ 8*t
          omega
        · intro y hy hX _ hya
          have hyv : y ≠ v := by intro he; subst y; exact hya (by simp [a])
          refine ⟨v, by simp [a], (hT y v hyv).mpr ?_⟩
          exact fun h => hX (Finset.mem_filter.mpr ⟨hy, h⟩)
    · let C := S \ low
      have hlows : low ⊆ S := Finset.filter_subset _ _
      have hC : C.Nonempty := by
        apply Finset.card_pos.mp
        change 0 < (S \ low).card
        rw [Finset.card_sdiff_of_subset hlows]
        change t ≤ S.card at hsize
        omega
      obtain ⟨v, hv, hhalf, hmin⟩ := minimumOutdegree T hloop hT C hC
      let B := C.filter (T v)
      have hvS := (Finset.mem_sdiff.mp hv).1
      have hdeg : 2*t ≤ (S.filter (T v)).card := by
        by_contra! hl
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvS, hl⟩)
      have hsplit : S.filter (T v) ⊆ B ∪ low := by
        intro w hw
        by_cases h : w ∈ low
        · exact Finset.mem_union_right _ h
        · obtain ⟨hwS, hvw⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwS, h⟩, hvw⟩)
      have ht : t = 2^(m+M) * 2 := by
        change 2^(m+1+M) = _
        rw [show m+1+M = m+M+1 by omega, pow_succ]
      have hbig := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      obtain ⟨q⟩ := ih B (by omega)
      have hBS (w) (hw : w ∈ B) : w ∈ S :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
      refine ⟨{a := v :: q.a, b := q.b, uncovered := q.uncovered,
               exceptional := low ∪ q.exceptional, sizeA := by simp [q.sizeA], sizeB := q.sizeB,
               ordered := List.pairwise_cons.mpr ⟨fun x hx => (Finset.mem_filter.mp (q.members x hx)).2, q.ordered⟩,
               members := ?_, uncovered_sub := fun _ h => hBS _ (q.uncovered_sub h),
               exceptional_sub := Finset.union_subset hlows (fun _ h => hBS _ (q.exceptional_sub h)),
               exceptional_bound := ?_, shrinks := ?_, degree := ?_, dominates := ?_}⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · exact hvS
        · exact hBS _ (q.members _ h)
      · have := Finset.card_union_le low q.exceptional
        have := q.exceptional_bound
        change (low ∪ q.exceptional).card ≤ 8*t
        omega
      · have hcard := Finset.card_le_card (Finset.sdiff_subset (s := S) (t := low))
        change 2 * B.card ≤ C.card at hhalf
        change C.card ≤ S.card at hcard
        rw [pow_succ]
        calc 2^m * 2 * q.uncovered.card = 2 * (2^m * q.uncovered.card) := by ring
             _ ≤ 2 * B.card := Nat.mul_le_mul_left _ q.shrinks
             _ ≤ S.card := hhalf.trans hcard
      · intro y hy _
        have hyC := (Finset.mem_filter.mp (q.uncovered_sub hy)).1
        have sub : C.filter (T y) ⊆ S.filter (T y) := by
          intro z hz
          obtain ⟨hzC, hyz⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hzC).1, hyz⟩
        exact q.shrinks.trans ((hmin y hyC).trans (Finset.card_le_card sub))
      · intro y hy hX hE hnot
        have hyC : y ∈ C := Finset.mem_sdiff.mpr ⟨hy, fun h => hX (Finset.mem_union_left _ h)⟩
        by_cases hvy : T v y
        · obtain ⟨x, hx, hyx⟩ := q.dominates y (Finset.mem_filter.mpr ⟨hyC, hvy⟩)
              (fun h => hX (Finset.mem_union_right _ h)) hE (fun h => hnot (List.mem_cons_of_mem _ h))
          exact ⟨x, List.mem_cons_of_mem _ hx, hyx⟩
        · have hyv : y ≠ v := by intro h; subst y; exact hnot List.mem_cons_self
          exact ⟨v, List.mem_cons_self, (hT y v hyv).mpr hvy⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A vertex whose score is exceeded by fewer than one in twenty-five vertices. -/
def HighlyRanked (score : V → ℕ) (v : V) : Prop :=
  25 * (Finset.univ.filter fun w => score v < score w).card < Fintype.card V

theorem manyHighlyRanked (score : V → ℕ) (Y : Finset V) (r : ℕ)
    (h : 25 * (r + Y.card) ≤ Fintype.card V) :
    ∃ H : Finset V, r ≤ H.card ∧ ∀ v ∈ H, v ∉ Y ∧ HighlyRanked score v := by
  classical
  let G := Finset.univ.filter (HighlyRanked score)
  refine ⟨G \ Y, ?_, fun v hv => ⟨(Finset.mem_sdiff.mp hv).2,
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2⟩⟩
  have lower : r + Y.card ≤ G.card := by
    by_contra! hlt
    obtain ⟨w,_,hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show G.card < (Finset.univ : Finset V).card by rw [Finset.card_univ]; omega)
    let bad := Finset.univ \ G
    obtain ⟨v,hv,hmax⟩ := bad.exists_max_image score
      ⟨w,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hw⟩⟩
    have sub : (Finset.univ.filter fun z => score v < score z) ⊆ G := by
      intro z hz
      by_contra hz'
      exact (Nat.not_lt_of_ge (hmax z (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hz'⟩)))
        (Finset.mem_filter.mp hz).2
    have count := Finset.card_le_card sub
    exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      unfold HighlyRanked
      omega⟩)
  have := Finset.le_card_sdiff Y G
  omega

/-- Four disjoint ordered blocks of an indominator, with a bound on the degree
of every uncovered vertex in the ambient tournament. -/
structure Dominator (T : V → V → Prop) [DecidableRel T] (m M p : ℕ) where
  a : List V
  b : List V
  c : List V
  d : List V
  exceptional : Finset V
  uncovered : Finset V
  lengths : a.length = M ∧ b.length = m ∧ c.length = m ∧ d.length = M
  distinct : (a ++ b ++ c ++ d).Nodup
  first : (a ++ b).Pairwise T
  middle : (b ++ c).Pairwise T
  last : (c ++ d).Pairwise T
  covers : ∀ v, v ∉ exceptional → v ∉ uncovered → v ∉ a ++ b ++ c ++ d →
    ∃ w ∈ b ++ c, T v w
  degree : ∀ v ∈ uncovered, p * uncovered.card ≤ (Finset.univ.filter (T v)).card

/-- Enlarging the exception leaves half the degree guarantee outside it. -/
theorem Dominator.robust {T : V → V → Prop} [DecidableRel T] {m M p}
    (D : Dominator T m M p) (Y : Finset V) (hXY : D.exceptional ⊆ Y)
    (hmin : ∀ v, 2 * Y.card ≤ (Finset.univ.filter (T v)).card) :
    (∀ v, v ∉ Y → v ∉ D.uncovered \ Y → v ∉ D.a ++ D.b ++ D.c ++ D.d →
      ∃ w ∈ D.b ++ D.c, T v w) ∧
    ∀ v ∈ D.uncovered \ Y, p * (D.uncovered \ Y).card ≤
      2 * ((Finset.univ.filter (T v)) \ Y).card := by
  constructor
  · intro v hv hu
    exact D.covers v (fun h => hv (hXY h)) (fun h => hu (Finset.mem_sdiff.mpr ⟨h,hv⟩))
  · intro v hv
    have h := D.degree v (Finset.mem_sdiff.mp hv).1
    have h' := Nat.mul_le_mul_left p (Finset.card_le_card (Finset.sdiff_subset (s := D.uncovered) (t := Y)))
    have h'' := Finset.le_card_sdiff Y (Finset.univ.filter (T v))
    specialize hmin v
    omega

omit [Fintype V] [DecidableEq V] in
private theorem fourBlocks {T : V → V → Prop} {m M : ℕ} {s : List V}
    (hl : s.length = M + m + m + M) (ho : s.Pairwise T) :
    ∃ a b c d : List V, s = a ++ b ++ c ++ d ∧
      (a.length = M ∧ b.length = m ∧ c.length = m ∧ d.length = M) ∧
      (a ++ b).Pairwise T ∧ (b ++ c).Pairwise T ∧ (c ++ d).Pairwise T := by
  let a := s.take M
  let t := s.drop M
  let b := t.take m
  let u := t.drop m
  let c := u.take m
  let d := u.drop m
  have eq : a ++ b ++ c ++ d = s := by
    simp only [List.append_assoc,a,b,c,d,List.take_append_drop,u,t]
  rw [← eq] at ho
  simp only [List.pairwise_append] at ho
  refine ⟨a,b,c,d,eq.symm,?_,?_,?_,?_⟩
  · simp [a,b,c,d,t,u,hl]
    omega
  · simpa only [List.pairwise_append] using ho.1.1
  · exact List.pairwise_append.mpr ⟨ho.1.1.2.1,ho.1.2.1,
      fun x hx => ho.1.2.2 x (List.mem_append_right _ hx)⟩
  · exact List.pairwise_append.mpr ⟨ho.1.2.1,ho.2.1,
      fun x hx => ho.2.2 x (List.mem_append_right _ hx)⟩

/-- Select the first two blocks among vertices of large in-degree. The bound
on the exceptional set depends only on the block sizes and the forbidden set. -/
theorem dominatorExists (T : V → V → Prop) [DecidableRel T] (hlp : ∀ v, ¬ T v v)
    (ht : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (m M : ℕ) (hm : 0 < m) (Y : Finset V)
    (hsize : 25 * (2^(M+m+m+M) + Y.card) ≤ Fintype.card V) :
    ∃ D : Dominator T m M (2^(m-1)), Y ⊆ D.exceptional ∧
      D.exceptional.card ≤ Y.card + (M+m+m+M) + 8 * 2^(m+M) ∧
      (∀ x ∈ D.a ++ D.b ++ D.c ++ D.d, x ∉ Y) ∧
      ∀ x ∈ D.a, HighlyRanked (fun v => (Finset.univ.filter (fun w => T w v)).card) x := by
  classical
  obtain ⟨H,hH,hgood⟩ := manyHighlyRanked (fun v => (Finset.univ.filter (fun w => T w v)).card) Y _ hsize
  obtain ⟨s,hlen,hnd,hs,ho⟩ := transitiveSubset T ht _ H hH
  obtain ⟨a,b,c,d,eq,lens,ab,bc,cd⟩ := fourBlocks hlen ho
  subst s
  let S := (a ++ b ++ c ++ d).toFinset
  have sizeS : S.card = M+m+m+M := (List.toFinset_card_of_nodup hnd).trans hlen
  have good := fun x hx => hgood x (hs x hx)
  let R := Finset.univ.filter fun v => v ∉ Y ∧ v ∉ S ∧ ∀ w ∈ b, ¬ T v w
  have avoid (v) (hv : v ∈ R) := (Finset.mem_filter.mp hv).2
  let base := Y ∪ S
  have baseSize : base.card ≤ Y.card + (M+m+m+M) := by
    simpa [base,sizeS] using Finset.card_union_le Y S
  have high (x) (hx : x ∈ a) := (good x (by simp [hx])).2
  by_cases enough : 2^(m+M) ≤ R.card
  · obtain ⟨q⟩ := predominatorExists T hlp ht m M R enough
    have cross (x) (hx : x ∈ b) (z) (hz : z ∈ q.a) : T x z := by
      have hr := avoid z (q.members z (List.mem_append_left _ hz))
      have ne : x ≠ z := by rintro rfl; exact hr.2.1 (by simp [S,hx])
      exact (ht x z ne).2 (hr.2.2 x hx)
    have ndq : (q.a ++ q.b).Nodup := q.ordered.imp (fun {x y} (e : T x y) (h : x = y) => hlp y (h ▸ e))
    have dis (x) (hx : x ∈ a ++ b) (y) (hy : y ∈ q.a ++ q.b) : x ≠ y := by
      rintro rfl
      exact (avoid x (q.members x hy)).2.1 (by simpa only [S,List.mem_toFinset,List.mem_append] using Or.inl (Or.inl hx))
    let X := base ∪ q.exceptional
    refine ⟨{
      a := a,b := b,c := q.a,d := q.b,exceptional := X,uncovered := q.uncovered,
      lengths := ⟨lens.1,lens.2.1,q.sizeA,q.sizeB⟩, distinct := ?_,first := ab,
      middle := List.pairwise_append.mpr ⟨(List.pairwise_append.mp ab).2.1,
        (List.pairwise_append.mp q.ordered).1,cross⟩, last := q.ordered,
      covers := ?_,degree := ?_},?_,?_,?_,high⟩
    · rw [List.append_assoc (a ++ b)]
      exact List.nodup_append.mpr ⟨(List.nodup_append.mp (List.nodup_append.mp hnd).1).1,ndq,dis⟩
    · intro v hv he hn
      by_cases hit : ∃ w ∈ b, T v w
      · obtain ⟨w,hw,e⟩ := hit
        exact ⟨w,List.mem_append_left _ hw,e⟩
      · have out := fun h => hv (Finset.mem_union_left q.exceptional h)
        have hr : v ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => out (Finset.mem_union_left S h),fun h => out (Finset.mem_union_right Y h),
          fun w hw e => hit ⟨w,hw,e⟩⟩
        obtain ⟨w,hw,e⟩ := q.dominates v hr (fun h => hv (Finset.mem_union_right _ h)) he
          (fun h => hn (by simp [h]))
        exact ⟨w,List.mem_append_right _ hw,e⟩
    · intro v hv
      exact (q.degree v hv hm).trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
    · exact fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    · have := Finset.card_union_le base q.exceptional
      have := q.exceptional_bound
      change (base ∪ q.exceptional).card ≤ _
      omega
    · intro v hv
      rw [List.append_assoc (a ++ b)] at hv
      rcases List.mem_append.mp hv with h | h
      · exact (good v (List.mem_append_left _ (List.mem_append_left _ h))).1
      · exact (avoid v (q.members v h)).1
  · refine ⟨{
      a := a,b := b,c := c,d := d,exceptional := base ∪ R,uncovered := ∅,
      lengths := lens,distinct := hnd,first := ab,middle := bc,last := cd,
      covers := ?_,degree := by simp},?_,?_,fun v hv => (good v hv).1,high⟩
    · intro v hv _ hvS
      by_contra! hn
      apply hv
      apply Finset.mem_union_right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
        by simpa [S] using hvS,fun w hw => hn w (List.mem_append_left _ hw)⟩
    · exact fun v hv => Finset.mem_union_left _ (Finset.mem_union_left _ hv)
    · have := Finset.card_union_le base R
      change (base ∪ R).card ≤ _
      omega

/-- Outdominators use the same four blocks in the reversed tournament. -/
theorem outdominatorExists (T : V → V → Prop) [DecidableRel T] (hlp : ∀ v, ¬ T v v)
    (ht : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (m M : ℕ) (hm : 0 < m) (Y : Finset V)
    (hsize : 25 * (2^(M+m+m+M) + Y.card) ≤ Fintype.card V) :
    ∃ D : Dominator (fun x y => T y x) m M (2^(m-1)), Y ⊆ D.exceptional ∧
      D.exceptional.card ≤ Y.card + (M+m+m+M) + 8 * 2^(m+M) ∧
      (∀ x ∈ D.a ++ D.b ++ D.c ++ D.d, x ∉ Y) ∧
      ∀ x ∈ D.a, HighlyRanked (fun v => (Finset.univ.filter (T v)).card) x :=
  dominatorExists (fun x y => T y x) hlp (fun x y h => ht y x h.symm) m M hm Y hsize

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- The five-path and four-path covers of a connector, in corresponding terminal order. -/
structure Connector {V : Type} (T : V → V → Prop) (sources sinks : Set V) where
  five : List (List V)
  four : List (List V)
  sizeFive : five.length = 5
  sizeFour : four.length = 4
  size : five.flatten.length ≤ 40
  distinct : five.flatten.Nodup
  same : four.flatten.Perm five.flatten
  starts : four.map List.head? = (five.map List.head?).take 4
  ends : four.map List.getLast? = (five.map List.getLast?).take 4
  paths : ∀ p ∈ four ++ five, p.IsChain T
  terminals : ∀ p ∈ five, ∃ x ∈ sources, ∃ y ∈ sinks, p.head? = some x ∧ p.getLast? = some y ∧ x ≠ y

abbrev ConnectorCell (q : ℕ) := Fin 9 × Fin q

def layoutArc {q : ℕ} (color : Fin q → Bool) (x y : ConnectorCell q) : Prop :=
  (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
  (x.2 = y.2 ∧ if color x.2 then x.1 < y.1 else y.1 < x.1)

private instance {q} (c : Fin q → Bool) : DecidableRel (layoutArc c) :=
  fun _x _y => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ ite _ _ _)))

private def rowPath {q : ℕ} (r : Fin 9) : List (ConnectorCell q) :=
  (List.finRange q).map fun j => (r,j)

/-- Splice the middle row into the other four paths, one vertex per column. -/
private def coverPath {q : ℕ} (c : Fin q → Bool) (insertMiddle : Bool) (i : Fin 4) : List (ConnectorCell q) :=
  let lo : Fin 9 := ⟨i.val,by omega⟩
  let hi : Fin 9 := ⟨i.val+5,by omega⟩
  if h : i.val < q then
    let j : Fin q := ⟨i,h⟩
    let pre := if c j then lo else hi
    let post := if c j then hi else lo
    (rowPath pre).take (i.val+1) ++ (if insertMiddle then [(4,j)] else []) ++
      (rowPath post).drop i.val
  else rowPath lo

private def layouts {q : ℕ} (c : Fin q → Bool) (four : Bool) : List (List (ConnectorCell q)) :=
  (List.finRange 4).map (coverPath c four) ++ (if four then [] else [rowPath 4])

private def LayoutGood {q : ℕ} (c : Fin q → Bool) : Prop :=
  let f := layouts c false
  let g := layouts c true
  f.length = 5 ∧ g.length = 4 ∧ f.flatten.length ≤ 40 ∧ f.flatten.Nodup ∧
  g.flatten.Perm f.flatten ∧ g.map List.head? = (f.map List.head?).take 4 ∧
  g.map List.getLast? = (f.map List.getLast?).take 4 ∧
  (∀ p ∈ g ++ f, p.IsChain (layoutArc c)) ∧
  (∀ p ∈ f, ∃ x ∈ p, ∃ y ∈ p, p.head? = some x ∧ p.getLast? = some y ∧
    x.2.val = 0 ∧ y.2.val + 1 = q ∧ x ≠ y)

private instance {q} (c : Fin q → Bool) : Decidable (LayoutGood c) := by
  unfold LayoutGood
  infer_instance

set_option maxHeartbeats 4000000 in
private theorem layoutsThree : ∀ c : Fin 3 → Bool, LayoutGood c := by decide

set_option maxHeartbeats 4000000 in
private theorem layoutsFour : ∀ c : Fin 4 → Bool, LayoutGood c := by decide

theorem connectorFromRows {V : Type} {T : V → V → Prop} {q : ℕ} (hq : q = 3 ∨ q = 4)
    (sources sinks : Set V) (v : ConnectorCell q ↪ V) (c : Fin q → Bool)
    (arcs : ∀ x y, layoutArc c x y → T (v x) (v y))
    (src : ∀ x : ConnectorCell q, x.2.val = 0 → v x ∈ sources)
    (snk : ∀ x : ConnectorCell q, x.2.val+1 = q → v x ∈ sinks) :
    ∃ C : Connector T sources sinks, ∀ z ∈ C.five.flatten, z ∈ Set.range v := by
  obtain ⟨f₅,f₄,size,nd,perm,starts,ends,paths,term⟩ : LayoutGood c := by
    rcases hq with rfl | rfl
    · exact layoutsThree c
    · exact layoutsFour c
  let f := layouts c false
  let g := layouts c true
  let F := f.map (List.map v)
  let G := g.map (List.map v)
  have flat (p : List (List (ConnectorCell q))) : (p.map (List.map v)).flatten = p.flatten.map v := List.map_flatten.symm
  refine ⟨{five := F, four := G, sizeFive := by simpa [F,f] using f₅,
           sizeFour := by simpa [G,g] using f₄, size := ?_, distinct := ?_, same := ?_,
           starts := ?_, ends := ?_, paths := ?_, terminals := ?_},?_⟩
  · rw [show F.flatten = _ from flat f,List.length_map]; exact size
  · exact (flat f) ▸ nd.map v.injective
  · rw [show F.flatten = _ from flat f,show G.flatten = _ from flat g]; exact perm.map v
  · have h := congrArg (List.map (Option.map v)) starts
    simpa [F,G,f,g,List.map_take,List.map_map,Function.comp_def] using h
  · have h := congrArg (List.map (Option.map v)) ends
    simpa [F,G,f,g,List.map_take,List.map_map,Function.comp_def] using h
  · intro p hp
    change p ∈ g.map _ ++ f.map _ at hp
    rw [← List.map_append] at hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact List.isChain_map_of_isChain v arcs (paths _ hr)
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,_,y,_,hx,hy,x₀,y₀,ne⟩ := term r hr
    exact ⟨_,src _ x₀,_,snk _ y₀,by simp [hx],by simp [hy],v.injective.ne ne⟩
  · intro z hz
    rw [show F.flatten = _ from flat f] at hz
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨x,rfl⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V]
variable (T : V → V → Prop) [DecidableRel T]
variable (hl : ∀ v, ¬ T v v) (ht : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))

omit [Fintype V] [DecidableEq V] [DecidableRel T] in
include ht in
theorem reverseOrientation (x y : V) (hne : x ≠ y) : T y x ↔ ¬T x y :=
  ht y x hne.symm

omit [Fintype V] in
include hl ht in
private theorem peak (S : Finset V) (hs : S.Nonempty) :
    ∃ v ∈ S, S.card ≤ 2 * (S.filter (T v)).card + 2 := by
  obtain ⟨v,hv,h,_⟩ := minimumOutdegree (fun x y => T y x) hl
    (reverseOrientation T ht) S hs
  let I := S.filter fun w => T w v
  let O := S.filter (T v)
  have sub : S ⊆ insert v (I ∪ O) := by
    intro w hw
    by_cases eq : w = v
    · simp [eq]
    · apply Finset.mem_insert_of_mem
      by_cases e : T w v
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw,e⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,(ht v w (Ne.symm eq)).2 e⟩)
  have := Finset.card_le_card sub
  have := Finset.card_insert_le v (I ∪ O)
  have := Finset.card_union_le I O
  change 2 * I.card ≤ S.card at h
  exact ⟨v,hv,by change S.card ≤ 2 * O.card + 2; omega⟩

include hl ht in
private theorem rankDegree (v : V) :
    Fintype.card V ≤ 2 * (Finset.univ.filter (T v)).card +
      (Finset.univ.filter fun w => (Finset.univ.filter (T v)).card <
        (Finset.univ.filter (T w)).card).card + 2 := by
  let O (w : V) := Finset.univ.filter (T w)
  let H := Finset.univ.filter fun w => (O v).card < (O w).card
  let S := Finset.univ \ H
  have memS : v ∈ S := by simp [S,H]
  obtain ⟨w,hw,h⟩ := peak T hl ht S ⟨v,memS⟩
  have hle : (O w).card ≤ (O v).card := by
    by_contra! hg
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
  have count : (S.filter (T w)).card ≤ (O w).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
  have total : S.card + H.card = Fintype.card V := by
    rw [← Finset.card_univ, ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ H)]
  change Fintype.card V ≤ 2 * (O v).card + H.card + 2
  omega

include hl ht in
/-- Find the internal vertices of a two- or three-edge path while avoiding F.
In the three-edge case each internal vertex belongs to only one of the two
endpoint neighborhoods. This keeps the per-neighborhood cost of a path at one. -/
theorem shortPathAvoiding (u v : V) (F : Finset V)
    (hu : HighlyRanked (fun w => (Finset.univ.filter (T w)).card) u)
    (hv : HighlyRanked (fun w => (Finset.univ.filter (fun z => T z w)).card) v)
    (hn : 100 ≤ Fintype.card V)
    (hF₁ : 25 * ((Finset.univ.filter (T u)) ∩ F).card ≤ Fintype.card V)
    (hF₂ : 25 * ((Finset.univ.filter (fun z => T z v)) ∩ F).card ≤ Fintype.card V) :
    (∃ w ∉ F, w ≠ u ∧ w ≠ v ∧ T u w ∧ T w v) ∨
    ∃ x ∉ F, ∃ y ∉ F, x ≠ u ∧ x ≠ v ∧ y ≠ u ∧ y ≠ v ∧ x ≠ y ∧
      T u x ∧ T x y ∧ T y v ∧ ¬T x v ∧ ¬T u y := by
  classical
  let O := Finset.univ.filter (T u)
  let I := Finset.univ.filter (fun z => T z v)
  let U := (O \ F).erase v
  let W := (I \ F).erase u
  let H := Finset.univ.filter fun w => O.card < (Finset.univ.filter (T w)).card
  let A := W \ H
  have du := rankDegree T hl ht u
  have dv := rankDegree (fun x y => T y x) hl (reverseOrientation T ht) v
  change 25 * H.card < Fintype.card V at hu
  change Fintype.card V ≤ 2 * O.card + H.card + 2 at du
  change 25 * (Finset.univ.filter fun w => I.card < (Finset.univ.filter (fun z => T z w)).card).card < _ at hv
  change 25 * (O ∩ F).card ≤ _ at hF₁
  change 25 * (I ∩ F).card ≤ _ at hF₂
  have dW : Fintype.card V ≤ 2 * I.card +
      (Finset.univ.filter fun w => I.card < (Finset.univ.filter (fun z => T z w)).card).card + 2 := dv
  have bU : O.card ≤ U.card + (O ∩ F).card + 1 := by
    have := Finset.card_sdiff_add_card_inter O F
    by_cases h : v ∈ O \ F
    · rw [show U.card = _ from Finset.card_erase_of_mem h]; omega
    · simp [U,h]
  have bW : I.card ≤ W.card + (I ∩ F).card + 1 := by
    have := Finset.card_sdiff_add_card_inter I F
    by_cases h : u ∈ I \ F
    · rw [show W.card = _ from Finset.card_erase_of_mem h]; omega
    · simp [W,h]
  have um {x} (hx : x ∈ U) : x ∉ F ∧ x ≠ u ∧ x ≠ v ∧ T u x := by
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hx
    obtain ⟨ho,hf⟩ := Finset.mem_sdiff.mp h
    have e := (Finset.mem_filter.mp ho).2
    exact ⟨hf,fun eq => hl u (eq ▸ e),hne,e⟩
  have wm {y} (hy : y ∈ W) : y ∉ F ∧ y ≠ u ∧ y ≠ v ∧ T y v := by
    obtain ⟨hne,h⟩ := Finset.mem_erase.mp hy
    obtain ⟨hi,hf⟩ := Finset.mem_sdiff.mp h
    have e := (Finset.mem_filter.mp hi).2
    exact ⟨hf,hne,fun eq => hl v (eq ▸ e),e⟩
  by_cases common : ∃ w ∉ F, w ≠ u ∧ w ≠ v ∧ T u w ∧ T w v
  · exact Or.inl common
  right
  have ux {x} (h : x ∈ U) : ¬ T x v := by
    obtain ⟨hf,hu',hv',e⟩ := um h
    exact fun e' => common ⟨x,hf,hu',hv',e,e'⟩
  have wy {y} (h : y ∈ W) : ¬ T u y := by
    obtain ⟨hf,hu',hv',e⟩ := wm h
    exact fun e' => common ⟨y,hf,hu',hv',e',e⟩
  by_cases edge : ∃ x ∈ U, ∃ y ∈ W, T x y
  · obtain ⟨x,hx,y,hy,e⟩ := edge
    obtain ⟨fx,xu,xv,ex⟩ := um hx
    obtain ⟨fy,yu,yv,ey⟩ := wm hy
    exact ⟨x,fx,y,fy,xu,xv,yu,yv,fun eq => hl y (eq ▸ e),ex,e,ey,ux hx,wy hy⟩
  exfalso
  have aSize := Finset.le_card_sdiff H W
  change W.card - H.card ≤ A.card at aSize
  have nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz,hzPeak⟩ := peak T hl ht A nonempty
  obtain ⟨hzW,hzH⟩ := Finset.mem_sdiff.mp hz
  have low : (Finset.univ.filter (T z)).card ≤ O.card := by
    by_contra! hg
    exact hzH (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩)
  have dis : Disjoint O W := Finset.disjoint_left.mpr fun y ho hw => wy hw (Finset.mem_filter.mp ho).2
  have upper : O.card + W.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint dis]
    exact Finset.card_le_univ _
  have dis' : Disjoint U (A.filter (T z)) := dis.mono
    (fun _ h => (Finset.mem_sdiff.mp (Finset.mem_erase.mp h).2).1)
    (fun _ h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1)
  have sub : U ∪ A.filter (T z) ⊆ Finset.univ.filter (T z) := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · have ne : z ≠ x := by rintro rfl; exact wy hzW (um hx).2.2.2
      exact (ht z x ne).2 (fun e => edge ⟨x,hx,z,hzW,e⟩)
    · exact (Finset.mem_filter.mp hx).2
  have bound := (Finset.card_le_card sub).trans low
  rw [Finset.card_union_of_disjoint dis'] at bound
  change 25 * (Finset.univ.filter fun w => I.card < (Finset.univ.filter (fun z => T z w)).card).card < _ at hv
  omega

/-- A directed simple path recorded by its internal vertices. -/
def ShortRoute (u v : V) (p : List V) : Prop :=
  0 < p.length ∧ p.length ≤ 2 ∧ (u :: (p ++ [v])).Nodup ∧ (u :: (p ++ [v])).IsChain T

include hl ht in
theorem selectShortRoute (u v : V) (hne : u ≠ v) (F : Finset V)
    (hu : HighlyRanked (fun w => (Finset.univ.filter (T w)).card) u)
    (hv : HighlyRanked (fun w => (Finset.univ.filter (fun z => T z w)).card) v)
    (hn : 100 ≤ Fintype.card V)
    (hF₁ : 25 * ((Finset.univ.filter (T u)) ∩ F).card ≤ Fintype.card V)
    (hF₂ : 25 * ((Finset.univ.filter (fun z => T z v)) ∩ F).card ≤ Fintype.card V) :
    ∃ p, ShortRoute T u v p ∧ (∀ z ∈ p, z ∉ F) ∧
      ((Finset.univ.filter (T u)) ∩ p.toFinset).card ≤ 1 ∧
      ((Finset.univ.filter (fun z => T z v)) ∩ p.toFinset).card ≤ 1 := by
  rcases shortPathAvoiding T hl ht u v F hu hv hn hF₁ hF₂ with ⟨w,hf,wu,wv,h₁,h₂⟩ |
    ⟨x,hx,y,hy,xu,xv,yu,yv,xy,h₁,h₂,h₃,h₄,h₅⟩
  · refine ⟨[w],?_,by simpa using hf,?_,?_⟩
    · simp [ShortRoute,hne,wu.symm,wv,h₁,h₂,List.isChain_cons_cons]
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    · exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
  · refine ⟨[x,y],?_,?_,?_,?_⟩
    · simp [ShortRoute,hne,xu.symm,xv,yu.symm,yv,xy,h₁,h₂,h₃,List.isChain_cons_cons]
    · simpa using And.intro hx hy
    · have sub : (Finset.univ.filter (T u)) ∩ [x,y].toFinset ⊆ {x} := by
        intro z hz
        obtain ⟨h,hm⟩ := Finset.mem_inter.mp hz
        rcases (show z = x ∨ z = y by simpa using hm) with rfl | rfl
        · simp
        · exact (h₅ (Finset.mem_filter.mp h).2).elim
      simpa using Finset.card_le_card sub
    · have sub : (Finset.univ.filter (fun z => T z v)) ∩ [x,y].toFinset ⊆ {y} := by
        intro z hz
        obtain ⟨h,hm⟩ := Finset.mem_inter.mp hz
        rcases (show z = x ∨ z = y by simpa using hm) with rfl | rfl
        · exact (h₄ (Finset.mem_filter.mp h).2).elim
        · simp
      simpa using Finset.card_le_card sub

include hl ht in
/-- For a tournament of order at least 100, the two ranked endpoints support
at least the ceiling of n/25 internally vertex-disjoint short paths. -/
theorem largeDegreeShortPaths (u v : V) (hne : u ≠ v)
    (hu : HighlyRanked (fun w => (Finset.univ.filter (T w)).card) u)
    (hv : HighlyRanked (fun w => (Finset.univ.filter (fun z => T z w)).card) v)
    (hn : 100 ≤ Fintype.card V) :
    ∃ P : Fin ((Fintype.card V + 24)/25) → List V,
      (∀ i, ShortRoute T u v (P i)) ∧
      ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  let O := Finset.univ.filter (T u)
  let I := Finset.univ.filter (fun z => T z v)
  have build (k) (hk : k ≤ (Fintype.card V + 24)/25) :
      ∃ (P : Fin k → List V) (F : Finset V), (O ∩ F).card ≤ k ∧ (I ∩ F).card ≤ k ∧
        (∀ i, ShortRoute T u v (P i)) ∧ (∀ i z, z ∈ P i → z ∈ F) ∧
        ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
    induction k with
    | zero => exact ⟨Fin.elim0,∅,by simp,by simp,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨P,F,hO,hI,hr,hm,hd⟩ := ih (by omega)
      obtain ⟨p,hp,avoid,cO,cI⟩ := selectShortRoute T hl ht u v hne F hu hv hn
        (by change 25 * (O ∩ F).card ≤ _; omega) (by change 25 * (I ∩ F).card ≤ _; omega)
      refine ⟨Fin.cons p P,F ∪ p.toFinset,?_,?_,Fin.forall_fin_succ.mpr ⟨hp,hr⟩,?_,?_⟩
      · rw [Finset.inter_union_distrib_left]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hO cO)
      · rw [Finset.inter_union_distrib_left]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hI cI)
      · refine Fin.forall_fin_succ.mpr ⟨fun z hz => Finset.mem_union_right _ (List.mem_toFinset.mpr hz),
          fun i z hz => Finset.mem_union_left _ (hm i z hz)⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h rfl).elim
        · exact fun _ z hz hz' => avoid z hz (hm _ z hz')
        · exact fun _ z hz hz' => avoid z hz' (hm _ z hz)
        · exact fun h => hd _ _ (fun eq => h (congrArg Fin.succ eq))
  obtain ⟨P,_,_,_,h,_,hd⟩ := build _ le_rfl
  exact ⟨P,h,hd⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- Greedily connect distinct prescribed terminal pairs. The same forbidden set
protects every terminal before the first internal vertex is selected. -/
theorem prescribedPaths {V : Type} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (hl : ∀ v, ¬ T v v)
    (ht : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (N : ℕ) (Y : Finset V)
    (v : Fin N × Bool ↪ V)
    (hs : ∀ i, HighlyRanked (fun w => (Finset.univ.filter (T w)).card) (v (i,false)))
    (he : ∀ i, HighlyRanked (fun w => (Finset.univ.filter (fun z => T z w)).card) (v (i,true)))
    (avoidY : ∀ p, v p ∉ Y)
    (hn : 100 ≤ Fintype.card V)
    (hy : 25 * (Y.card + 4*N) ≤ Fintype.card V) :
    ∃ P : Fin N → List V,
      (∀ i, (P i).Nodup ∧ (P i).IsChain T ∧ ((P i).length = 3 ∨ (P i).length = 4) ∧
        (P i).head? = some (v (i,false)) ∧ (P i).getLast? = some (v (i,true)) ∧ ∀ z ∈ P i, z ∉ Y) ∧
      ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j := by
  let base := Y ∪ Finset.univ.map v
  have bSize : base.card ≤ Y.card + 2*N := by
    simpa [base,Nat.mul_comm] using Finset.card_union_le Y (Finset.univ.map v)
  have inBase (p) : v p ∈ base := Finset.mem_union_right _ (Finset.mem_map.mpr ⟨p,Finset.mem_univ _,rfl⟩)
  have build (k : ℕ) (hk : k ≤ N) (e : Fin k ↪ Fin N) :
      ∃ (p : Fin k → List V) (F : Finset V), base ⊆ F ∧ F.card ≤ base.card + 2*k ∧
        (∀ i, ShortRoute T (v (e i,false)) (v (e i,true)) (p i) ∧
          ∀ z ∈ p i, z ∈ F ∧ z ∉ base) ∧ ∀ i j, i ≠ j → ∀ z ∈ p i, z ∉ p j := by
    induction k with
    | zero => exact ⟨Fin.elim0,base,le_rfl,by simp,fun i => i.elim0,fun i => i.elim0⟩
    | succ k ih =>
      let tail : Fin k ↪ Fin N := Fin.succEmb k |>.trans e
      obtain ⟨p,F,hb,hc,hr,hd⟩ := ih (by omega) tail
      have small (S : Finset V) : 25*(S ∩ F).card ≤ Fintype.card V := by
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S) (s₂ := F))
        omega
      have hne : v (e 0,false) ≠ v (e 0,true) := v.injective.ne (by simp)
      obtain ⟨q,hq,ha,_,_⟩ := selectShortRoute T hl ht _ _ hne F (hs _) (he _) hn (small _) (small _)
      refine ⟨Fin.cons q p,F ∪ q.toFinset, fun _ h => Finset.mem_union_left _ (hb h),?_,?_,?_⟩
      · have := Finset.card_union_le F q.toFinset
        have := List.toFinset_card_le (l := q)
        have := hq.2.1
        omega
      · refine Fin.forall_fin_succ.mpr ⟨⟨hq,fun z hz => ⟨Finset.mem_union_right _ (List.mem_toFinset.mpr hz),fun h => ha z hz (hb h)⟩⟩,
          fun i => ⟨(hr i).1,fun z hz => ⟨Finset.mem_union_left _ ((hr i).2 z hz).1,((hr i).2 z hz).2⟩⟩⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h rfl).elim
        · exact fun _ z hz hz' => ha z hz ((hr _).2 z hz').1
        · exact fun _ z hz hz' => ha z hz' ((hr _).2 z hz).1
        · exact fun h => hd _ _ (fun eq => h (congrArg Fin.succ eq))
  obtain ⟨p,F,_,_,hp,hd⟩ := build N le_rfl (Function.Embedding.refl _)
  let P i := v (i,false) :: (p i ++ [v (i,true)])
  refine ⟨P,?_,?_⟩
  · intro i
    obtain ⟨⟨plen,plen',hnd,hchain⟩,hf⟩ := hp i
    refine ⟨hnd,hchain,by simp only [P,List.length_cons,List.length_append,List.length_nil]; omega,
      rfl,List.getLast?_concat (l := v (i,false) :: p i),?_⟩
    intro z hz
    simp only [P,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | h | rfl
    · exact avoidY _
    · exact fun hy' => (hf _ h).2 (Finset.mem_union_left _ hy')
    · exact avoidY _
  · intro i j hne z hi hj
    have outside (i : Fin N) (a : Fin N × Bool) : v a ∉ p i :=
      fun h => ((hp i).2 _ h).2 (inBase a)
    have diff (b c : Bool) : v (i,b) ≠ v (j,c) :=
      fun h => hne (congrArg Prod.fst (v.injective h))
    simp only [P,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl | hi | rfl <;> rcases hj with hj | hj | hj
    · exact diff _ _ hj
    · exact outside _ _ hj
    · exact diff _ _ hj
    · exact outside _ _ (hj ▸ hi)
    · exact hd _ _ hne _ hi hj
    · exact outside _ _ (hj ▸ hi)
    · exact diff _ _ hj
    · exact outside _ _ hj
    · exact diff _ _ hj

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- Repeated pigeonhole selection gives an ordered set on which every pair has
the same color. The coloring itself need not be symmetric. -/
theorem homogeneousPairs {C : Type} [Fintype C] [Nonempty C] (k : ℕ) :
    ∃ N : ℕ, ∀ χ : Fin N → Fin N → C, ∃ e : Fin k ↪ Fin N,
      ∃ c, ∀ i j, i < j → χ (e i) (e j) = c := by
  classical
  let r := Fintype.card C
  let bound : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ b => r*b+1)
  let n := r*k
  obtain ⟨N,hN⟩ : ∃ N : ℕ, bound n = N := ⟨_,rfl⟩
  refine ⟨N, fun χ => ?_⟩
  have grow {α : Type} [DecidableEq α] (χ : α → α → C) (d : ℕ) (S : Finset α) (hs : bound d ≤ S.card) :
      ∃ e : Fin d ↪ α, ∃ col : Fin d → C,
        (∀ i, e i ∈ S) ∧ ∀ i j, i < j → χ (e i) (e j) = col i := by
    induction d generalizing S with
    | zero => exact ⟨⟨Fin.elim0,fun i => i.elim0⟩,Fin.elim0,fun i => i.elim0,fun i => i.elim0⟩
    | succ d ih =>
      change r * bound d + 1 ≤ S.card at hs
      obtain ⟨v,hv⟩ := (Finset.card_pos (s := S)).mp (by omega : 0 < S.card)
      let R : Finset α := S.erase v
      obtain ⟨c,_,hb⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
        (s := R) (t := Finset.univ) (f := χ v) (fun _ _ => Finset.mem_univ _)
        Finset.univ_nonempty (n := bound d) (by dsimp only [R]; rw [Finset.card_erase_of_mem hv,Finset.card_univ]; change r * bound d ≤ S.card - 1; omega)
      obtain ⟨e,col,hm,hc⟩ := ih _ hb
      have facts (i : Fin d) : e i ∈ R ∧ χ v (e i) = c := Finset.mem_filter.mp (hm i)
      have no : v ∉ Set.range e := by
        rintro ⟨i,hi⟩
        exact (Finset.mem_erase.mp (facts i).1).1 hi
      refine ⟨⟨Fin.cons v e,Fin.cons_injective_of_injective no e.injective⟩,Fin.cons c col,?_,?_⟩
      · exact Fin.forall_fin_succ.mpr ⟨hv,fun i => (Finset.mem_erase.mp (facts i).1).2⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp
        · exact fun _ => (facts _).2
        · simp
        · exact fun h => hc _ _ (Fin.succ_lt_succ_iff.mp h)
  obtain ⟨e,col,_,hc⟩  := grow (α := Fin N) χ n (Finset.univ : Finset (Fin N)) (by simp [hN])
  obtain ⟨c,hc'⟩ := Fintype.exists_le_card_fiber_of_mul_le_card col
    (n := k) (by simp [n,r])
  obtain ⟨I,hI,hSize⟩ := Finset.exists_subset_card_eq hc'
  let g := I.orderEmbOfFin hSize
  refine ⟨g.toEmbedding.trans e,c,fun i j h => ?_⟩
  exact (hc _ _ (g.strictMono h)).trans (Finset.mem_filter.mp (hI (I.orderEmbOfFin_mem hSize i))).2

theorem halfMatrix {m : ℕ} (hm : 0 < m) (M : Fin (2*m) → Fin (2*m) → Bool) :
    (∃ j, m ≤ (Finset.univ.filter (fun i => M i j = true)).card) ∨
    (∃ i, m ≤ (Finset.univ.filter (fun j => M i j = false)).card) := by
  classical
  by_contra! bad
  let W := Fin (2*m)
  let F (i : W) := (Finset.univ.filter fun j => M i j = false).card
  let G (j : W) := (Finset.univ.filter fun i => M i j = false).card
  have heq : ∑ i, F i = ∑ j, G j := by
    simp only [F,G,Finset.card_filter]
    exact Finset.sum_comm
  have strong (j : W) : m < G j := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => M i j = true)
    simp only [Bool.not_eq_true,Finset.card_univ,Fintype.card_fin] at h
    have := bad.1 j
    change m < (Finset.univ.filter fun i => M i j = false).card
    omega
  let _ : Nonempty W := ⟨⟨0,by omega⟩⟩
  exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    (fun (i : W) _ => lt_trans (bad.2 i) (strong i))).ne heq

/-- With disjoint blocks indexed by rows of a table, choose t blocks and l
other rows. The same m positions in every chosen block point to the same
single position in every target row. -/
theorem linkerRamsey (m t l : ℕ) (hm : 0 < m) :
    ∃ N : ℕ, ∀ {V : Type} (T : V → V → Prop)
      (_ : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (v : Fin N → Fin (2*m) → V)
      (_ : ∀ i j, i ≠ j → ∀ a b, v i a ≠ v j b),
      ∃ (I : Fin t ↪ Fin N) (J : Fin l ↪ Fin N) (S : Finset (Fin (2*m))) (b : Fin (2*m)),
        S.card = m ∧ (∀ i j, I i ≠ J j) ∧ ∀ i j a, a ∈ S → T (v (I i) a) (v (J j) b) := by
  classical
  obtain ⟨N,hN⟩ := homogeneousPairs (C := Fin (2*m) → Fin (2*m) → Bool) (t+l)
  refine ⟨N,fun T ht v dis => ?_⟩
  obtain ⟨e,M,hM⟩ := hN (fun i j a b => decide (T (v i a) (v j b)))
  have pull {i j : Fin (t+l)} (h : i < j) (a b) :
      decide (T (v (e i) a) (v (e j) b)) = M a b := congrFun (congrFun (hM i j h) a) b
  rcases halfMatrix hm M with ⟨b,hb⟩ | ⟨b,hb⟩
  · obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hb
    let left : Fin t ↪ Fin (t+l) := ⟨fun i => ⟨i,by omega⟩, fun _ _ h => Fin.ext (congrArg (fun z : Fin (t+l) => z.val) h)⟩
    let right : Fin l ↪ Fin (t+l) := ⟨fun i => ⟨t+i,by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hlt (i j) : left i < right j := by change i.val < t+j.val; omega
    refine ⟨left.trans e,right.trans e,S,b,hs,fun i j => e.injective.ne (hlt i j).ne,?_⟩
    exact fun i j a ha => of_decide_eq_true ((pull (hlt i j) a b).trans (Finset.mem_filter.mp (hS ha)).2)
  · obtain ⟨S,hS,hs⟩ := Finset.exists_subset_card_eq hb
    let left : Fin l ↪ Fin (t+l) := ⟨fun i => ⟨i,by omega⟩, fun _ _ h => Fin.ext (congrArg (fun z : Fin (t+l) => z.val) h)⟩
    let right : Fin t ↪ Fin (t+l) := ⟨fun i => ⟨l+i,by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    have hlt (i j) : left j < right i := by change j.val < l+i.val; omega
    have ne (i j) := e.injective.ne (hlt i j).ne'
    refine ⟨right.trans e,left.trans e,S,b,hs,ne,?_⟩
    intro i j a ha
    apply (ht _ _ (dis _ _ (ne i j) a b)).2
    exact of_decide_eq_false ((pull (hlt i j) b a).trans (Finset.mem_filter.mp (hS ha)).2)

end Thomassen.Linkers


namespace Thomassen.Linkers

private theorem connectorRowCount (q : ℕ) (hq : q = 3 ∨ q = 4) :
    ∃ R : ℕ, ∀ {V : Type} (T : V → V → Prop)
      (_ : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
      (v : Fin R × Fin q ↪ V)
      (_ : ∀ i (a b : Fin q), a.val+1 = b.val → T (v (i,a)) (v (i,b)))
      (S Z : Set V)
      (_ : ∀ i (a : Fin q), a.val = 0 → v (i,a) ∈ S)
      (_ : ∀ i (a : Fin q), a.val+1 = q → v (i,a) ∈ Z),
      ∃ C : Connector T S Z, ∀ z ∈ C.five.flatten, z ∈ Set.range v := by
  classical
  obtain ⟨R,hR⟩ := homogeneousPairs (C := Fin q → Bool) 9
  refine ⟨R,?_⟩
  intro V T ht v adj S Z src snk
  obtain ⟨e,c,hc⟩ := hR (fun i j k => decide (T (v (i,k)) (v (j,k))))
  let g : ConnectorCell q ↪ V := (e.prodMap (Function.Embedding.refl _)).trans v
  have arcs (x y : ConnectorCell q) (h : layoutArc c x y) : T (g x) (g y) := by
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact adj _ _ _ h
    · change (if c a then i < j else j < i) at h
      cases hcol : c a with
      | true =>
        have lt : i < j := by simpa [hcol] using h
        exact of_decide_eq_true ((congrFun (hc i j lt) a).trans hcol)
      | false =>
        have lt : j < i := by simpa [hcol] using h
        apply (ht _ _ (g.injective.ne (fun eq => lt.ne' (congrArg Prod.fst eq)))).2
        exact of_decide_eq_false ((congrFun (hc j i lt) a).trans hcol)
  obtain ⟨C,hC⟩ := connectorFromRows hq S Z g c arcs (fun x => src _ _) (fun x => snk _ _)
  exact ⟨C,fun z hz => by obtain ⟨x,rfl⟩ := hC z hz; exact ⟨_,rfl⟩⟩

set_option maxHeartbeats 1200000 in
/-- Pokrovskiy's connector with prescribed source and sink pools and a forbidden set.
The order and forbidden-set margins are stated together to allow slack in constants. -/
theorem connectorExists :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
      (_ : ∀ v, ¬ T v v) (_ : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (Y : Finset V)
      (v : Fin N × Bool ↪ V)
      (_ : ∀ i, HighlyRanked (fun w => (Finset.univ.filter (T w)).card) (v (i,false)))
      (_ : ∀ i, HighlyRanked (fun w => (Finset.univ.filter (fun z => T z w)).card) (v (i,true)))
      (_ : ∀ p, v p ∉ Y) (_ : 100 ≤ Fintype.card V) (_ : 25*(Y.card+4*N) ≤ Fintype.card V),
      ∃ C : Connector T (Set.range fun i => v (i,false)) (Set.range fun i => v (i,true)),
        ∀ z ∈ C.five.flatten, z ∉ Y := by
  classical
  obtain ⟨R₃,H₃⟩ := connectorRowCount 3 (Or.inl rfl)
  obtain ⟨R₄,H₄⟩ := connectorRowCount 4 (Or.inr rfl)
  let N := R₃+R₄
  refine ⟨N,?_⟩
  intro V _ _ T _ hl ht Y v hs he hv hn hy
  obtain ⟨P,hP,dis⟩ := prescribedPaths T hl ht N Y v hs he hv hn hy
  have select {q R : ℕ} (I : Finset (Fin N)) (hI : R ≤ I.card) (len : ∀ i ∈ I, (P i).length = q)
      (build : ∀ (v' : Fin R × Fin q ↪ _) (_ : ∀ i (a b : Fin q), a.val+1=b.val → T (v' (i,a)) (v' (i,b)))
        (S Z : Set _) (_ : ∀ i (a : Fin q), a.val=0 → v' (i,a) ∈ S)
        (_ : ∀ i (a : Fin q), a.val+1=q → v' (i,a) ∈ Z),
        ∃ C : Connector T S Z, ∀ z ∈ C.five.flatten, z ∈ Set.range v') :
      ∃ C : Connector T (Set.range fun i => v (i,false)) (Set.range fun i => v (i,true)),
        ∀ z ∈ C.five.flatten, z ∉ Y := by
    obtain ⟨J,hJI,hJ⟩ := Finset.exists_subset_card_eq hI
    let e := J.orderEmbOfFin hJ
    have lens i : (P (e i)).length = q := len _ (hJI (J.orderEmbOfFin_mem hJ i))
    let w (x : Fin R × Fin q) := (P (e x.1))[x.2.val]'(by rw [lens]; exact x.2.isLt)
    have inj : Function.Injective w := by
      rintro ⟨i,a⟩ ⟨j,b⟩ eq
      by_cases eqi : i = j
      · subst j
        have eqab : a.val = b.val := (hP (e i)).1.getElem_inj_iff.mp eq
        exact Prod.ext rfl (Fin.ext eqab)
      · exact (dis _ _ (e.injective.ne eqi) _ (List.getElem_mem ..)
          (show w (i,a) ∈ P (e j) from eq.symm ▸ List.getElem_mem ..)).elim
    let g := (⟨w,inj⟩ : Fin R × Fin q ↪ _)
    have adj i (a b : Fin q) (h : a.val+1=b.val) : T (g (i,a)) (g (i,b)) := by
      have := List.isChain_iff_getElem.mp (hP (e i)).2.1 a.val (by rw [h,lens]; exact b.isLt)
      change T (w (i,a)) (w (i,b))
      dsimp only [w]
      simpa only [h] using this
    have src i (a : Fin q) (h : a.val = 0) : g (i,a) ∈ Set.range fun j => v (j,false) := by
      refine ⟨e i,?_⟩
      have eq := (hP (e i)).2.2.2.1
      rw [List.head?_eq_getElem?,← h,List.getElem?_eq_getElem (by rw [lens]; exact a.isLt)] at eq
      exact (Option.some.inj eq).symm
    have snk i (a : Fin q) (h : a.val+1 = q) : g (i,a) ∈ Set.range fun j => v (j,true) := by
      refine ⟨e i,?_⟩
      have eq := (hP (e i)).2.2.2.2.1
      have idx : (P (e i)).length-1 = a.val := by rw [lens]; omega
      rw [List.getLast?_eq_getElem?,idx,List.getElem?_eq_getElem (by rw [lens]; exact a.isLt)] at eq
      exact (Option.some.inj eq).symm
    obtain ⟨C,hC⟩ := build g adj _ _ src snk
    refine ⟨C,fun z hz => ?_⟩
    obtain ⟨⟨i,a⟩,rfl⟩ := hC z hz
    exact (hP (e i)).2.2.2.2.2 _ (List.getElem_mem ..)
  let I := Finset.univ.filter fun i => (P i).length = 3
  by_cases hI : R₃ ≤ I.card
  · exact select I hI (fun _ h => (Finset.mem_filter.mp h).2) (H₃ T ht)
  · let J := Finset.univ \ I
    have hJ : R₄ ≤ J.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
      change J.card + I.card = _ at h
      simp only [Finset.card_univ,Fintype.card_fin] at h
      dsimp [N] at h
      omega
    exact select J hJ (fun i hi => ((hP i).2.2.1).resolve_left (fun h =>
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))) (H₄ T ht)

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V]
variable {T : V → V → Prop} [DecidableRel T]

def Dominator.vertices {m M p} (D : Dominator T m M p) : Finset V :=
  (D.a ++ D.b ++ D.c ++ D.d).toFinset

theorem Dominator.vertexCount {m M p} (D : Dominator T m M p) :
    D.vertices.card = M+m+m+M := by
  obtain ⟨ha,hb,hc,hd⟩ := D.lengths
  rw [Dominator.vertices,List.toFinset_card_of_nodup D.distinct]
  simp only [List.length_append,ha,hb,hc,hd]

def dominatorCost (m M : ℕ) := 2*(M+m+m+M) + 8*2^(m+M)

/-- Disjoint dominators with a single exception set containing all their vertices.
They can later be paired through Menger paths in the graph with the other
dominator vertices deleted. -/
theorem dominatorFamily (hl : ∀ v, ¬ T v v) (ht : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (m M k : ℕ) (hm : 0 < m) (Y : Finset V)
    (hn : 25 * (2^(M+m+m+M) + (Y.card + k*dominatorCost m M)) ≤ Fintype.card V) :
    ∃ (D : Fin k → Dominator T m M (2^(m-1))) (X : Finset V),
      Y ⊆ X ∧ X.card ≤ Y.card+k*dominatorCost m M ∧
      (∀ i, (D i).exceptional ⊆ X ∧ (D i).vertices ⊆ X ∧ Disjoint (D i).vertices Y ∧
        ∀ v ∈ (D i).a, HighlyRanked (fun x => (Finset.univ.filter (fun y => T y x)).card) v) ∧
      ∀ i j, i ≠ j → Disjoint (D i).vertices (D j).vertices := by
  induction k with
  | zero => exact ⟨Fin.elim0,Y,le_rfl,by simp,fun i => i.elim0,fun i => i.elim0⟩
  | succ k ih =>
    rw [Nat.succ_mul k] at hn ⊢
    obtain ⟨D,X,hy,hx,hD,dis⟩ := ih (by omega)
    obtain ⟨E,he,hc,avoid,high⟩ := dominatorExists T hl ht m M hm X (by omega)
    let Z := E.exceptional ∪ E.vertices
    have XZ : X ⊆ Z := fun _ h => Finset.mem_union_left _ (he h)
    have newDis : Disjoint E.vertices X := Finset.disjoint_left.mpr fun v h => avoid v (List.mem_toFinset.mp h)
    refine ⟨Fin.cons E D,Z,hy.trans XZ,?_,?_,?_⟩
    · have card := Finset.card_union_le E.exceptional E.vertices
      rw [E.vertexCount] at card
      change (E.exceptional ∪ E.vertices).card ≤ _
      unfold dominatorCost
      unfold dominatorCost at hx
      omega
    · refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
      · exact ⟨Finset.subset_union_left,Finset.subset_union_right,newDis.mono_right hy,high⟩
      · intro i
        exact ⟨(hD i).1.trans XZ,(hD i).2.1.trans XZ,(hD i).2.2⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (h rfl).elim
      · exact fun _ => newDis.mono_right (hD _).2.1
      · exact fun _ => (newDis.mono_right (hD _).2.1).symm
      · exact fun h => dis _ _ (fun eq => h (congrArg Fin.succ eq))

end Thomassen.Linkers


namespace Thomassen.Linkers

abbrev BlockVertex := Fin 4 × Fin 8

def blockArc (x y : BlockVertex) : Prop :=
  (x.1 = y.1 ∧ x.2 < y.2) ∨ x.1.val+1 = y.1.val

private instance : DecidableRel blockArc := fun x y =>
  inferInstanceAs (Decidable ((x.1 = y.1 ∧ x.2 < y.2) ∨ x.1.val+1 = y.1.val))

private def blockRow (i : Fin 4) : List BlockVertex :=
  (List.finRange 8).map (fun j => (i,j))

private def blockGrid := (List.finRange 4).flatMap blockRow

/-- Start at the prescribed cell, using one cell from each later block. -/
private def entryPath (v : BlockVertex) : List BlockVertex :=
  v :: ((List.finRange 4).filter fun i => v.1 < i).map (fun i => (i,0))

/-- The other four paths each take a nonempty consecutive segment of every row. -/
private def crossingPaths (omitCells : List BlockVertex) (k : ℕ) : List (List BlockVertex) :=
  (List.range k).map fun j => (List.finRange 4).flatMap fun i =>
    let row := (blockRow i).filter fun x => x ∉ omitCells
    if j+1 = k then row.drop j else (row.drop j).take 1

def blockCover (x : Option BlockVertex) : List (List BlockVertex) :=
  match x with
  | some v => entryPath v :: crossingPaths (entryPath v) 4
  | none => crossingPaths [] 5

private def validBlockCover (x : Option BlockVertex) : Prop :=
  let paths := blockCover x
  paths.length = 5 ∧ paths.flatten.Perm blockGrid ∧ paths.flatten.Nodup ∧
  (∀ p ∈ paths, p.IsChain blockArc ∧ ∃ v ∈ p, p.getLast? = some v ∧ v.1 = 3) ∧
  (∀ p ∈ (if x.isSome then paths.tail else paths), ∃ v ∈ p, p.head? = some v ∧ v.1 = 0) ∧
  (∀ v ∈ x, ∃ p ∈ paths, paths.head? = some p ∧ p.head? = some v)

private instance (x : Option BlockVertex) : Decidable (validBlockCover x) := by
  unfold validBlockCover
  infer_instance

set_option maxHeartbeats 4000000 in
private theorem allBlockCovers : ∀ x, validBlockCover x := by decide

theorem blockGrid_mem (x : BlockVertex) : x ∈ blockGrid := by
  obtain ⟨i,j⟩ := x
  simp [blockGrid,blockRow]

/-- Within a dominator, five paths partition its 32 vertices. One may start
at a prescribed cell; the other starts are in block one and all ends are in block four. -/
theorem dominatorPathPartition {V : Type} {T : V → V → Prop} (g : BlockVertex ↪ V)
    (arc : ∀ x y, blockArc x y → T (g x) (g y)) (x : Option BlockVertex) :
    ∃ P : List (List V), P.length = 5 ∧ P.flatten.Nodup ∧
      (∀ z, z ∈ P.flatten ↔ z ∈ Set.range g) ∧
      (∀ p ∈ P, p.IsChain T ∧ ∃ j, p.getLast? = some (g (3,j))) ∧
      (∀ p ∈ (if x.isSome then P.tail else P), ∃ j, p.head? = some (g (0,j))) ∧
      (∀ v ∈ x, ∃ p ∈ P, P.head? = some p ∧ p.head? = some (g v)) := by
  let Q := blockCover x
  obtain ⟨h₁,perm,nd,hd,hs,hx⟩ := allBlockCovers x
  let P := Q.map (List.map g)
  have flat : P.flatten = Q.flatten.map g := List.map_flatten.symm
  refine ⟨P,by simpa [P,Q] using h₁,flat ▸ nd.map g.injective,?_,?_,?_,?_⟩
  · intro z
    rw [flat,List.mem_map]
    exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,perm.mem_iff.mpr (blockGrid_mem i),h⟩⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hc,⟨⟨i,j⟩,_,he,hi⟩⟩ := hd _ hq
    dsimp only at hi
    subst i
    exact ⟨List.isChain_map_of_isChain g arc hc,j,by simp [he]⟩
  · intro p hp
    have eq : (if x.isSome then P.tail else P) =
        (if x.isSome then Q.tail else Q).map (List.map g) := by
      split <;> simp [P]
    rw [eq] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨⟨i,j⟩,_,he,hi⟩ := hs _ hq
    dsimp only at hi
    subst i
    exact ⟨j,by simp [he]⟩
  · intro v hv
    obtain ⟨q,hq,hfirst,hstart⟩ := hx v hv
    exact ⟨q.map g,List.mem_map.mpr ⟨q,hq,rfl⟩,by simp [P,Q,hfirst],by simp [hstart]⟩

/-- Label the actual four blocks by the checked 4-by-8 grid. -/
theorem Dominator.grid {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    [DecidableRel T] {p : ℕ} (D : Dominator T 8 8 p) :
    ∃ g : BlockVertex ↪ V, (∀ x y, blockArc x y → T (g x) (g y)) ∧
      (∀ z, z ∈ D.vertices ↔ z ∈ Set.range g) ∧
      (∀ j, g (0,j) ∈ D.a) ∧ (∀ j, g (3,j) ∈ D.d) := by
  let row : Fin 4 → List V := ![D.a,D.b,D.c,D.d]
  obtain ⟨ha,hb,hc,hd⟩ := D.lengths
  have len (i : Fin 4) : (row i).length = 8 := by
    fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd
  let w (x : BlockVertex) := (row x.1)[x.2.val]'(by rw [len]; exact x.2.isLt)
  have mapRow (i) : (blockRow i).map w = row i := by
    apply List.ext_getElem
    · simp [blockRow,len]
    · intro j hj hk
      simp [blockRow,w]
  have mapped : blockGrid.map w = D.a ++ D.b ++ D.c ++ D.d := by
    change ((blockRow 0) ++ (blockRow 1) ++ (blockRow 2) ++ (blockRow 3) ++ []).map w = _
    simp only [List.append_nil,List.map_append,mapRow]
    rfl
  have ng : blockGrid.Nodup := by decide
  have nw := List.nodup_map_iff_inj_on ng |>.mp (mapped.symm ▸ D.distinct)
  have inj : Function.Injective w := fun x y h => nw _ (blockGrid_mem x) _ (blockGrid_mem y) h
  refine ⟨⟨w,inj⟩,?_,?_,fun j => List.getElem_mem ..,fun j => List.getElem_mem ..⟩
  · have same (i : Fin 4) : (row i).Pairwise T := by
      fin_cases i
      · exact (List.pairwise_append.mp D.first).1
      · exact (List.pairwise_append.mp D.first).2.1
      · exact (List.pairwise_append.mp D.last).1
      · exact (List.pairwise_append.mp D.last).2.1
    have next (i j : Fin 4) (h : i.val+1 = j.val) : (row i ++ row j).Pairwise T := by
      fin_cases i <;> fin_cases j <;> first | exact D.first | exact D.middle | exact D.last | contradiction
    rintro ⟨i,a⟩ ⟨j,b⟩ (⟨rfl,h⟩ | h)
    · exact List.pairwise_iff_getElem.mp (same _) _ _ (by rw [len]; exact a.isLt)
        (by rw [len]; exact b.isLt) h
    · exact (List.pairwise_append.mp (next _ _ h)).2.2 _ (List.getElem_mem ..) _ (List.getElem_mem ..)
  · intro z
    change z ∈ (D.a ++ D.b ++ D.c ++ D.d).toFinset ↔ ∃ x, w x = z
    rw [List.mem_toFinset,← mapped,List.mem_map]
    exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,blockGrid_mem a,h⟩⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T]

/-- Reduce the first and last blocks after Ramsey selection, retaining their order. -/
theorem Dominator.trim {m M p M' p' : ℕ} (D : Dominator T m M p) (a d : List V)
    (ha : a.Sublist D.a) (hd : d.Sublist D.d) (la : a.length = M') (ld : d.length = M')
    (X : Finset V) (he : D.exceptional ⊆ X) (hv : D.vertices ⊆ X) (hp : p' ≤ p) :
    ∃ D' : Dominator T m M' p', D'.a = a ∧ D'.b = D.b ∧ D'.c = D.c ∧ D'.d = d ∧
      D'.exceptional = X ∧ D'.uncovered = D.uncovered ∧ D'.vertices ⊆ D.vertices := by
  have ab := ha.append_right D.b
  have sub := (ab.append_right D.c).append hd
  refine ⟨{ a := a, b := D.b, c := D.c, d := d,exceptional := X, uncovered := D.uncovered,
            lengths := ⟨la,D.lengths.2.1,D.lengths.2.2.1,ld⟩,
            distinct := sub.nodup D.distinct,first := D.first.sublist ab,middle := D.middle,
            last := D.last.sublist (hd.append_left D.c), covers := ?_,degree := ?_ },
    rfl,rfl,rfl,rfl,rfl,rfl,fun z hz => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hz))⟩
  · intro v hX hU _
    exact D.covers v (fun h => hX (he h)) hU (fun h => hX (hv (List.mem_toFinset.mpr h)))
  · exact fun z hz => (Nat.mul_le_mul_right _ hp).trans (D.degree z hz)

/-- The labelled components of a t-linker. The through paths may have arbitrary length. -/
structure LinkerParts (T : V → V → Prop) [DecidableRel T] (t : ℕ) where
  indom : Fin t → Dominator T 8 8 8
  outdom : Fin t → Dominator (fun x y => T y x) 8 8 8
  connector : Fin t → Connector T Set.univ Set.univ
  path : Fin (5*t) → List V

abbrev LinkerIndex (t : ℕ) := (Fin t ⊕ Fin t) ⊕ (Fin t ⊕ Fin (5*t))

def LinkerParts.part {t} (L : LinkerParts T t) : LinkerIndex t → Finset V
  | .inl (.inl i) => (L.indom i).vertices
  | .inl (.inr i) => (L.outdom i).vertices
  | .inr (.inl i) => (L.connector i).five.flatten.toFinset
  | .inr (.inr i) => (L.path i).toFinset

def LinkerParts.vertices {t} (L : LinkerParts T t) : Finset V := Finset.univ.biUnion L.part

/-- Pokrovskiy's linker. The uniform cross-block size comparison is equivalent to the
comparison between the smallest set on one side and the largest on the other. -/
structure Linker (T : V → V → Prop) [DecidableRel T] (t : ℕ) (X : Finset V)
    extends LinkerParts T t where
  disjoint : ∀ i j, i ≠ j → Disjoint (toLinkerParts.part i) (toLinkerParts.part j)
  inException : ∀ i, (indom i).exceptional = X ∧ (indom i).vertices ⊆ X
  outException : ∀ i, (outdom i).exceptional = X ∧ (outdom i).vertices ⊆ X
  connectorException : ∀ i, (connector i).five.flatten.toFinset ⊆ X
  through : ∀ j, path j ≠ [] ∧ (path j).Nodup ∧ (path j).IsChain T
  inOrder : Antitone fun i => (indom i).uncovered.card
  outOrder : Antitone fun i => (outdom i).uncovered.card
  comparison : (∀ i j, (indom i).uncovered.card ≤ (outdom j).uncovered.card) ∨
    (∀ i j, (outdom j).uncovered.card ≤ (indom i).uncovered.card)
  fromSink : ∀ i j p, p ∈ (connector j).five → ∀ v ∈ p.getLast?, ∀ w ∈ (indom i).a, T v w
  toSource : ∀ i j p, p ∈ (connector j).five → ∀ v ∈ (outdom i).a, ∀ w ∈ p.head?, T v w
  toPath : ∀ i j v, v ∈ (indom i).d → ∀ w ∈ (path j).head?, T v w
  fromPath : ∀ i j v, v ∈ (path j).getLast? → ∀ w ∈ (outdom i).d, T v w

end Thomassen.Linkers


namespace Thomassen.DirectedMenger

/- The Hall matching and trace argument is adapted from
   OMA.FiniteMenger in the local Erdős 599 formalization. -/
variable {V I : Type} (T : V → V → Prop) (A B : Set V)

private def Step : V ⊕ I → V ⊕ I → Prop
  | .inl x, .inl y => x = y ∨ T x y
  | .inr _, .inl y => y ∈ A
  | .inl x, .inr _ => x ∈ B
  | .inr _, .inr _ => False

/-- A simple directed path grown from its start, stored in travel order. -/
inductive Route (T : V → V → Prop) (A : Set V) : V → List V → Prop where
  | start {v} : v ∈ A → Route T A v [v]
  | extend {u v p} : Route T A u p → T u v → v ∉ p → Route T A v (p ++ [v])

theorem Route.properties {T : V → V → Prop} {A : Set V} {b p} (r : Route T A b p) :
    p.Nodup ∧ p.IsChain T ∧ p.getLast? = some b ∧ ∃ a ∈ A, p.head? = some a := by
  induction r with
  | start h => exact ⟨by simp,by simp,rfl,_,h,rfl⟩
  | extend r e fresh ih =>
    obtain ⟨nd,ch,last,a,ha,first⟩ := ih
    exact ⟨by exact List.nodup_append.mpr ⟨nd,by simp,fun x hx y hy eq => fresh ((eq.trans (List.mem_singleton.mp hy)) ▸ hx)⟩,
      ch.append (by simp) (by simpa [last] using e),
      List.getLast?_concat, a,ha,by simp [first]⟩

theorem Route.prefixTo {T : V → V → Prop} {A : Set V} {u p} (h : Route T A u p)
    {v} (hv : v ∈ p) : ∃ q, Route T A v q ∧ ∀ z ∈ q, z ∈ p := by
  induction h with
  | start ha =>
    cases List.mem_singleton.mp hv
    exact ⟨_, .start ha, fun _ => id⟩
  | extend h e fresh ih =>
    rcases List.mem_append.mp hv with h' | h'
    · obtain ⟨q,hq,hs⟩ := ih h'
      exact ⟨q,hq,fun z hz => List.mem_append_left _ (hs z hz)⟩
    · cases List.mem_singleton.mp h'
      exact ⟨_, .extend h e fresh, fun _ => id⟩

def Cut (C : Finset V) : Prop :=
  ∀ b ∈ B, ∀ p, Route T A b p → ∃ v ∈ p, v ∈ C

private theorem exit_cut [DecidableEq V] (X Y : Finset V)
    (ha : ∀ x ∈ A, x ∈ Y) (hb : ∀ x ∈ B, x ∉ X)
    (hn : ∀ x ∈ X, ∀ y, T x y → y ∈ Y) : Cut T A B (Y \ X) := by
  intro b hb' p h
  have aux {w q} (r : Route T A w q) :
      (∃ v ∈ q, v ∈ Y \ X) ∨ w ∈ X := by
    induction r with
    | @start v hv =>
      by_cases h : v ∈ X
      · exact Or.inr h
      · exact Or.inl ⟨v, by simp, Finset.mem_sdiff.mpr ⟨ha v hv,h⟩⟩
    | @extend u v q _ e _ ih =>
      rcases ih with ⟨z,hz,hc⟩ | hu
      · exact Or.inl ⟨z,List.mem_append_left _ hz,hc⟩
      · by_cases h : v ∈ X
        · exact Or.inr h
        · exact Or.inl ⟨v, by simp, Finset.mem_sdiff.mpr ⟨hn u hu v e,h⟩⟩
  exact (aux h).resolve_right (hb b hb')

private theorem assignment [Fintype V] (k : ℕ)
    (hmin : ∀ C, Cut T A B C → k ≤ C.card) :
    ∃ f : V ⊕ Fin k → V ⊕ Fin k, Function.Injective f ∧
      ∀ x, Step T A B x (f x) := by
  classical
  let t (x : V ⊕ Fin k) := Finset.univ.filter (Step T A B x)
  have hall (s : Finset (V ⊕ Fin k)) : s.card ≤ (s.biUnion t).card := by
    let N := s.biUnion t
    have edge {x y} (hx : x ∈ s) (h : Step T A B x y) : y ∈ N :=
      Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    have sub : s.toLeft ⊆ N.toLeft := fun x hx =>
      Finset.mem_toLeft.mpr (edge (Finset.mem_toLeft.mp hx) (Or.inl rfl))
    have hsub := Finset.card_le_card sub
    have h₁ := s.card_toLeft_add_card_toRight
    have h₂ := N.card_toLeft_add_card_toRight
    change s.card ≤ N.card
    rcases s.toRight.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [h, Finset.card_empty] at h₁
      omega
    have hk : s.toRight.card ≤ k := by simpa using s.toRight.card_le_univ
    by_cases hb : ∃ x ∈ B, x ∈ s.toLeft
    · obtain ⟨x, hx, hxs⟩ := hb
      have heq : N.toRight = Finset.univ := Finset.eq_univ_of_forall fun j =>
        Finset.mem_toRight.mpr (edge (Finset.mem_toLeft.mp hxs) hx)
      simp [heq] at h₂
      omega
    · have hc : Cut T A B (N.toLeft \ s.toLeft) :=
        exit_cut T A B _ _
          (fun y hy => Finset.mem_toLeft.mpr (edge (Finset.mem_toRight.mp hi) hy))
          (fun x hx hxs => hb ⟨x, hx, hxs⟩)
          (fun x hx y he => Finset.mem_toLeft.mpr (edge (Finset.mem_toLeft.mp hx) (Or.inr he)))
      have h := hmin _ hc
      have hcard := Finset.card_sdiff_add_card_eq_card sub
      omega
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  exact ⟨f, hf, fun x => (Finset.mem_filter.mp (ht x)).2⟩

private inductive Trace (f : V ⊕ I → V ⊕ I) (i : I) : V → Prop where
  | start {v} : f (.inr i) = .inl v → Trace f i v
  | step {u v} : Trace f i u → f (.inl u) = .inl v → Trace f i v

private theorem Trace.unique {f : V ⊕ I → V ⊕ I} (hf : Function.Injective f)
    {i j : I} {v : V} (hi : Trace f i v) (hj : Trace f j v) : i = j := by
  induction hi with
  | start h =>
    cases hj with
    | start h' => exact Sum.inr.inj (hf (h.trans h'.symm))
    | step _ h' => cases hf (h.trans h'.symm)
  | step hp h ih =>
    cases hj with
    | start h' => cases hf (h.trans h'.symm)
    | step hq h' =>
      cases Sum.inl.inj (hf (h.trans h'.symm))
      exact ih hq

private theorem trace_route {f : V ⊕ I → V ⊕ I} (h : ∀ x, Step T A B x (f x))
    {i : I} {v : V} (hv : Trace f i v) :
    ∃ p, Route T A v p ∧ ∀ z ∈ p, Trace f i z := by
  have valid {x y} (e : f x = y) : Step T A B x y := e ▸ h x
  induction hv with
  | start he =>
    exact ⟨_, .start (valid he), fun z hz => (List.mem_singleton.mp hz) ▸ Trace.start he⟩
  | @step u v hp he ih =>
    obtain ⟨p,hr,hw⟩ := ih
    by_cases hmem : v ∈ p
    · obtain ⟨q,hq,hs⟩ := hr.prefixTo hmem
      exact ⟨q,hq,fun z hz => hw z (hs z hz)⟩
    · have hh : u = v ∨ T u v := valid he
      rcases hh with rfl | hadj
      · exact ⟨p,hr,hw⟩
      · refine ⟨_,hr.extend hadj hmem,fun z hz => ?_⟩
        rcases List.mem_append.mp hz with hz | hz
        · exact hw z hz
        · cases List.mem_singleton.mp hz
          exact hp.step he

private theorem trace_end [Finite V] [Finite I] {f : V ⊕ I → V ⊕ I}
    (hf : Function.Injective f) (h : ∀ x, Step T A B x (f x)) (i : I) :
    ∃ v ∈ B, Trace f i v := by
  have valid {x y} (e : f x = y) : Step T A B x y := e ▸ h x
  by_contra hn
  have all_iter (n : ℕ) : ∃ v, f^[n+1] (.inr i) = .inl v ∧ Trace f i v := by
    induction n with
    | zero =>
      cases he : f (.inr i) with
      | inl v => exact ⟨v, he, .start he⟩
      | inr j => exact False.elim (show False from valid he)
    | succ n ih =>
      obtain ⟨u, hu, ht⟩ := ih
      rw [Function.iterate_succ_apply', hu]
      cases he : f (.inl u) with
      | inl v => exact ⟨v, rfl, ht.step he⟩
      | inr j => exact (hn ⟨u, valid he, ht⟩).elim
  obtain ⟨n, hn', hp⟩ := Function.mem_periodicPts.mp (hf.mem_periodicPts (.inr i))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn'.ne'
  obtain ⟨v, hv, _⟩ := all_iter m
  cases hv.symm.trans hp


/-- Directed, vertex-disjoint set-to-set Menger, with cuts allowed to contain endpoints. -/
theorem paths_of_cut_bound [Fintype V] (m : ℕ)
    (hmin : ∀ C, Cut T A B C → m ≤ C.card) :
    ∃ (p : Fin m → List V) (b : Fin m → V),
      (∀ i, b i ∈ B ∧ Route T A (b i) (p i)) ∧
      ∀ i j, i ≠ j → ∀ v ∈ p i, v ∉ p j := by
  classical
  obtain ⟨f,hf,hs⟩ := assignment T A B m hmin
  choose b hb ht using trace_end T A B hf hs
  choose p hr hp using fun i => trace_route T A B hs (ht i)
  exact ⟨p,b,fun i => ⟨hb i,hr i⟩,fun i j hij v h h' =>
    hij (Trace.unique hf (hp i v h) (hp j v h'))⟩

/-- Disjoint paths after first deleting a prescribed forbidden set. -/
theorem paths_avoiding [Fintype V] [DecidableEq V] {f m : ℕ}
    (hc : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T f)
    (Y S Z : Finset V) (hm : Y.card + m ≤ f) (hSY : Disjoint S Y) (hZY : Disjoint Z Y) (hS : m ≤ S.card) (hZ : m ≤ Z.card) :
    ∃ (p : Fin m → List V) (b : Fin m → V),
      (∀ i, b i ∈ Z ∧ Route (fun u v => T u v ∧ u ∉ Y ∧ v ∉ Y) (↑S) (b i) (p i)) ∧
      ∀ i j, i ≠ j → ∀ v ∈ p i, v ∉ p j := by
  apply paths_of_cut_bound (fun u v => T u v ∧ u ∉ Y ∧ v ∉ Y) (↑S) (↑Z)
  intro C hcut
  by_contra! hsmall
  obtain ⟨a,ha,haC⟩ := Finset.exists_mem_notMem_of_card_lt_card (show C.card < S.card by omega)
  obtain ⟨b,hb,hbC⟩ := Finset.exists_mem_notMem_of_card_lt_card (show C.card < Z.card by omega)
  have hsize := Finset.card_union_le C Y
  have reach := hc.2 (C ∪ Y) (by omega) a b
    (fun h => (Finset.mem_union.mp h).elim haC (Finset.disjoint_left.mp hSY ha))
    (fun h => (Finset.mem_union.mp h).elim hbC (Finset.disjoint_left.mp hZY hb))
  have build {x} (h : Relation.ReflTransGen (fun u v => T u v ∧ u ∉ C ∪ Y ∧ v ∉ C ∪ Y) a x) :
      ∃ p, Route (fun u v => T u v ∧ u ∉ Y ∧ v ∉ Y) (↑S) x p ∧ ∀ z ∈ p, z ∉ C := by
    induction h with
    | refl => exact ⟨_, .start ha, by simpa using haC⟩
    | @tail u v _ e ih =>
      obtain ⟨p,hr,hw⟩ := ih
      by_cases hv : v ∈ p
      · obtain ⟨q,hq,hs⟩ := hr.prefixTo hv
        exact ⟨q,hq,fun z hz => hw z (hs z hz)⟩
      · exact ⟨_,hr.extend ⟨e.1,fun h => e.2.1 (Finset.mem_union_right _ h),fun h => e.2.2 (Finset.mem_union_right _ h)⟩ hv, by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hw z hz
          · cases List.mem_singleton.mp hz
            exact fun h => e.2.2 (Finset.mem_union_left _ h)⟩
  obtain ⟨p,hr,hw⟩ := build reach
  obtain ⟨v,hv,hvC⟩ := hcut b hb p hr
  exact hw v hv hvC

/-- Strong connectivity supplies the cut lower bound, even for overlapping endpoint sets. -/
theorem paths_of_connectivity [Fintype V] [DecidableEq V] {f m : ℕ}
    (hc : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T f)
    (hm : m ≤ f) (S Z : Finset V) (hS : m ≤ S.card) (hZ : m ≤ Z.card) :
    ∃ (p : Fin m → List V) (b : Fin m → V),
      (∀ i, b i ∈ Z ∧ Route T (↑S) (b i) (p i)) ∧
      ∀ i j, i ≠ j → ∀ v ∈ p i, v ∉ p j := by
  simpa using paths_avoiding T (f := f) (m := m) hc ∅ S Z (by simpa using hm)
    (by simp) (by simp) hS hZ

end Thomassen.DirectedMenger


namespace Thomassen.Linkers

open Thomassen.DirectedMenger

/-- Connect all starts to all ends, in some permutation, while avoiding a forbidden set. -/
theorem routeTerminals {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    {f m : ℕ} (hc : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T f)
    (s t : Fin m ↪ V) (Y : Finset V) (hm : Y.card + m ≤ f)
    (hs : ∀ i, s i ∉ Y) (ht : ∀ i, t i ∉ Y) :
    ∃ (σ : Equiv.Perm (Fin m)) (P : Fin m → List V),
      (∀ i, (P i).Nodup ∧ (P i).IsChain T ∧ (P i).head? = some (s i) ∧
        (P i).getLast? = some (t (σ i)) ∧ ∀ x ∈ P i, x ∉ Y) ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
  classical
  let S := Finset.univ.map s
  let Z := Finset.univ.map t
  have dis (g : Fin m ↪ V) (h : ∀ i, g i ∉ Y) : Disjoint (Finset.univ.map g) Y := by
    apply Finset.disjoint_left.mpr
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
    exact h i
  obtain ⟨P,b,hr,hd⟩ := paths_avoiding T hc Y S Z hm (dis s hs) (dis t ht) (by simp [S]) (by simp [Z])
  have endpoints (i) : ∃ a c : Fin m, (P i).head? = some (s a) ∧ (P i).getLast? = some (t c) := by
    obtain ⟨hb,r⟩ := hr i
    obtain ⟨_,_,last,x,hx,head⟩ := r.properties
    obtain ⟨c,_,hc⟩ := Finset.mem_map.mp hb
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hx
    exact ⟨a,c,ha ▸ head,hc ▸ last⟩
  choose a c head last using endpoints
  have ainj : Function.Injective a := by
    intro i j eq
    by_contra h
    exact hd i j h _ (List.mem_of_head? (head i)) (eq ▸ List.mem_of_head? (head j))
  have cinj : Function.Injective c := by
    intro i j eq
    by_contra h
    exact hd i j h _ (List.mem_of_getLast? (last i)) (eq ▸ List.mem_of_getLast? (last j))
  let α := Equiv.ofBijective a ⟨ainj,Finite.surjective_of_injective ainj⟩
  let γ := Equiv.ofBijective c ⟨cinj,Finite.surjective_of_injective cinj⟩
  refine ⟨α.symm.trans γ,fun i => P (α.symm i),fun i => ?_,
    fun i j h => hd _ _ (α.symm.injective.ne h)⟩
  let j := α.symm i
  have R := (hr j).2
  obtain ⟨nd,ch,_,_⟩ := R.properties
  have starts : a j = i := α.apply_symm_apply i
  refine ⟨nd,ch.imp (fun _ _ h => h.1),(head j).trans (congrArg (fun n => some (s n)) starts),last j,?_⟩
  have outside {z p} (r : Route (fun u w => T u w ∧ u ∉ Y ∧ w ∉ Y) (↑S) z p) :
      ∀ w ∈ p, w ∉ Y := by
    induction r with
    | start hz =>
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hz
      simpa using hs i
    | extend _ e _ ih =>
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · exact ih w h
      · cases List.mem_singleton.mp h
        exact e.2.2
  exact outside R

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T]

/-- Last vertex of block four, the head of an indominator. For the reversed
tournament this is the tail of the corresponding outdominator. -/
def Dominator.tip (D : Dominator T 8 16 128) : V :=
  D.d.getLast (by intro h; have := D.lengths.2.2.2; simp [h] at this)

theorem Dominator.tip_mem (D : Dominator T 8 16 128) : D.tip ∈ D.vertices := by
  have h : D.tip ∈ D.d := List.getLast_mem _
  exact List.mem_toFinset.mpr (List.mem_append_right _ h)

structure Prelinker (T : V → V → Prop) [DecidableRel T] where
  indom : Dominator T 8 16 128
  outdom : Dominator (fun x y => T y x) 8 16 128
  path : List V
  simple : path.Nodup
  directed : path.IsChain T
  first : path.head? = some indom.tip
  last : path.getLast? = some outdom.tip
  separate : Disjoint indom.vertices outdom.vertices
  meetsIn : ∀ z ∈ path, z ∈ indom.vertices → z = indom.tip
  meetsOut : ∀ z ∈ path, z ∈ outdom.vertices → z = outdom.tip
  highIn : ∀ z ∈ indom.a, HighlyRanked (fun w => (Finset.univ.filter (fun y => T y w)).card) z
  highOut : ∀ z ∈ outdom.a, HighlyRanked (fun w => (Finset.univ.filter (T w)).card) z

def Prelinker.vertices (H : Prelinker T) : Finset V :=
  H.indom.vertices ∪ H.outdom.vertices ∪ H.path.toFinset

/-- Construct disjoint prelinkers with a single bounded exceptional set.
The constant is deliberately loose, since the upstream statement only asks for existence. -/
theorem prelinkerFamily (k : ℕ) :
    ∃ f Xmax : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (T : V → V → Prop) [DecidableRel T] (_ : ∀ v, ¬T v v)
      (_ : ∀ x y, x ≠ y → (T x y ↔ ¬T y x))
      (_ : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T f),
      ∃ (H : Fin k → Prelinker T) (X : Finset V), X.card ≤ Xmax ∧
        (∀ i, (H i).indom.exceptional ⊆ X ∧ (H i).indom.vertices ⊆ X ∧
          (H i).outdom.exceptional ⊆ X ∧ (H i).outdom.vertices ⊆ X) ∧
        ∀ i j, i ≠ j → Disjoint (H i).vertices (H j).vertices := by
  let cost := dominatorCost 8 16
  let C := 2*(k*cost)
  let f := 25*(2^(16+8+8+16) + C) + C + k
  refine ⟨f,C,?_⟩
  intro V _ _ T _ hl ht hc
  classical
  have order := hc.1
  obtain ⟨A,X,_,hx,ha,ad⟩ := dominatorFamily (T := T) hl ht 8 16 k (by decide) ∅
    (by simp only [Finset.card_empty,zero_add]; change 25*(_+k*cost) ≤ _; dsimp only [f,C] at order; omega)
  have xsize : X.card ≤ k*cost := by simpa [cost] using hx
  obtain ⟨B,Z,xz,hz,hb,bd⟩ := dominatorFamily (T := fun x y => T y x) hl (fun x y h => ht y x h.symm)
    8 16 k (by decide) X (by change 25*(_+(X.card+k*cost)) ≤ _; dsimp only [f,C] at order; omega)
  have zsize : Z.card ≤ C := by change Z.card ≤ X.card + k*cost at hz; dsimp only [C]; omega
  have ab (i j) : Disjoint (A i).vertices (B j).vertices := ((hb j).2.2.1.mono_right (ha i).2.1).symm
  let a : Fin k ↪ V := ⟨fun i => (A i).tip,fun i j eq => by
    by_contra ne
    exact Finset.disjoint_left.mp (ad i j ne) (A i).tip_mem (show (A i).tip ∈ (A j).vertices from by change (A i).tip = (A j).tip at eq; rw [eq]; exact (A j).tip_mem)⟩
  let b : Fin k ↪ V := ⟨fun i => (B i).tip,fun i j eq => by
    by_contra ne
    exact Finset.disjoint_left.mp (bd i j ne) (B i).tip_mem (show (B i).tip ∈ (B j).vertices from by change (B i).tip = (B j).tip at eq; rw [eq]; exact (B j).tip_mem)⟩
  let E := Finset.univ.map a ∪ Finset.univ.map b
  let Y := Z \ E
  have aE i : a i ∈ E := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have bE i : b i ∈ E := Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  obtain ⟨σ,P,hp,pd⟩ := routeTerminals hc a b Y
    (by have h := Finset.card_le_card (Finset.sdiff_subset (s := Z) (t := E)); change Y.card ≤ Z.card at h; dsimp only [f]; omega)
    (fun i h => (Finset.mem_sdiff.mp h).2 (aE i)) (fun i h => (Finset.mem_sdiff.mp h).2 (bE i))
  have incidentA {i j z} (hzp : z ∈ P i) (hza : z ∈ (A j).vertices) : i = j ∧ z = a j := by
    have hzZ := xz ((ha j).2.1 hza)
    have hzE : z ∈ E := by by_contra h; exact (hp i).2.2.2.2 _ hzp (Finset.mem_sdiff.mpr ⟨hzZ,h⟩)
    rcases Finset.mem_union.mp hzE with h | h
    · obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp h
      have lj : l = j := by by_contra ne; exact Finset.disjoint_left.mp (ad l j ne) (A l).tip_mem hza
      subst l
      refine ⟨?_,rfl⟩
      by_contra ne
      exact pd i j ne _ hzp (List.mem_of_head? (hp j).2.2.1)
    · obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.disjoint_left.mp (ab j l) hza (B l).tip_mem).elim
  have incidentB {i j z} (hzp : z ∈ P i) (hzb : z ∈ (B (σ j)).vertices) : i = j ∧ z = b (σ j) := by
    have hzZ := (hb (σ j)).2.1 hzb
    have hzE : z ∈ E := by by_contra h; exact (hp i).2.2.2.2 _ hzp (Finset.mem_sdiff.mpr ⟨hzZ,h⟩)
    rcases Finset.mem_union.mp hzE with h | h
    · obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp h
      exact (Finset.disjoint_left.mp (ab l (σ j)) (A l).tip_mem hzb).elim
    · obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp h
      have lj : l = σ j := by by_contra ne; exact Finset.disjoint_left.mp (bd l (σ j) ne) (B l).tip_mem hzb
      subst l
      refine ⟨?_,rfl⟩
      by_contra ne
      exact pd i j ne _ hzp (List.mem_of_getLast? (hp j).2.2.2.1)
  let H (i) : Prelinker T := {
    indom := A i, outdom := B (σ i), path := P i, simple := (hp i).1, directed := (hp i).2.1,
    first := (hp i).2.2.1, last := (hp i).2.2.2.1, separate := ab _ _,
    meetsIn := fun _ h₁ h₂ => (incidentA h₁ h₂).2, meetsOut := fun _ h₁ h₂ => (incidentB h₁ h₂).2,
    highIn := (ha i).2.2.2, highOut := (hb (σ i)).2.2.2 }
  refine ⟨H,Z,zsize,fun i => ⟨(ha i).1.trans xz,(ha i).2.1.trans xz,(hb _).1,(hb _).2.1⟩,?_⟩
  intro i j ne
  refine Finset.disjoint_left.mpr fun z hi hj => ?_
  simp only [H,Prelinker.vertices,Finset.mem_union,List.mem_toFinset] at hi hj
  rcases hi with (ai | bi) | pi <;> rcases hj with (aj | bj) | pj
  · exact Finset.disjoint_left.mp (ad i j ne) ai aj
  · exact Finset.disjoint_left.mp (ab _ _) ai bj
  · exact ne (incidentA pj ai).1.symm
  · exact Finset.disjoint_left.mp (ab _ _) aj bi
  · exact Finset.disjoint_left.mp (bd _ _ (σ.injective.ne ne)) bi bj
  · exact ne (incidentB pj bi).1.symm
  · exact ne (incidentA pi aj).1
  · exact ne (incidentB pi bj).1
  · exact pd i j ne z pi pj

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- Among one hundred disjoint groups there is one using at most a hundredth of the vertices. -/
private theorem selectGroup {V : Type} [Fintype V] [DecidableEq V] (r : ℕ)
    (G : Fin (100*r) → Finset V) (dis : ∀ i j, i ≠ j → Disjoint (G i) (G j)) :
    ∃ (e : Fin r ↪ Fin (100*r)) (Z : Finset V),
      100*Z.card ≤ Fintype.card V ∧ ∀ i, G (e i) ⊆ Z := by
  let e (i : Fin 100) : Fin r ↪ Fin (100*r) :=
    ⟨fun j => finProdFinEquiv (i,j),fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  let Z (i) := Finset.univ.biUnion fun j => G (e i j)
  have pair : (↑(Finset.univ : Finset (Fin 100)) : Set _).PairwiseDisjoint Z := by
    intro i _ j _ h
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (dis _ _ (fun he => h (congrArg Prod.fst (finProdFinEquiv.injective he)))) ha hb
  have total : ∑ i, (Z i).card ≤ Fintype.card V := by
    rw [← Finset.card_biUnion pair]
    exact Finset.card_le_univ _
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image (fun j => (Z j).card) Finset.univ_nonempty
  have hsmall := Finset.sum_le_sum hmin
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hsmall
  exact ⟨e i,Z i,hsmall.trans total,fun j => Finset.subset_biUnion_of_mem (fun a => G (e i a)) (Finset.mem_univ j)⟩

/-- The prelinker claim with an arbitrary reserve for future connectors or exceptional vertices. -/
theorem prelinkerClaim (r reserve : ℕ) :
    ∃ f Xmax : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (T : V → V → Prop) [DecidableRel T] (_ : ∀ v, ¬T v v)
      (_ : ∀ x y, x ≠ y → (T x y ↔ ¬T y x))
      (_ : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T f),
      ∃ (H : Fin r → Prelinker T) (X Z : Finset V), X.card ≤ Xmax ∧
        50*(Z.card+reserve) ≤ Fintype.card V ∧
        (∀ v, 2*(X.card+reserve) ≤ (Finset.univ.filter (T v)).card ∧
          2*(X.card+reserve) ≤ (Finset.univ.filter (fun w => T w v)).card) ∧
        (∀ i, (H i).indom.exceptional ⊆ X ∧ (H i).indom.vertices ⊆ X ∧
          (H i).outdom.exceptional ⊆ X ∧ (H i).outdom.vertices ⊆ X ∧ (H i).vertices ⊆ Z) ∧
        ∀ i j, i ≠ j → Disjoint (H i).vertices (H j).vertices := by
  obtain ⟨g,C,Hg⟩ := prelinkerFamily (100*r)
  let f := g + 2*(C+reserve) + 100*reserve
  refine ⟨f,C,?_⟩
  intro V _ _ T _ hl ht hc
  have le : g ≤ f := by dsimp [f]; omega
  have hc' : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T g :=
    ⟨le.trans_lt hc.1,fun S h => hc.2 S (h.trans_le le)⟩
  obtain ⟨H,X,hx,he,hd⟩ := Hg T hl ht hc'
  obtain ⟨e,Z,hz,hcover⟩ := selectGroup r (fun i => (H i).vertices) hd
  refine ⟨fun j => H (e j),X,Z,hx,?_,?_,?_,fun i j h => hd _ _ (e.injective.ne h)⟩
  · have ho := hc.1
    dsimp only [f] at ho
    omega
  · intro v
    have sem := minimumSemidegree hc hl v
    dsimp only [f] at sem
    omega
  · intro i
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he (e i)
    exact ⟨h₁,h₂,h₃,h₄,hcover i⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- Order five roles along four constraints. Each successive step has its own binary
weight, so distinct roles have distinct offsets whichever way the four arrows point. -/
private def offset (dir : Fin 4 → Bool) (i : Fin 5) : Fin 16 :=
  ⟨(∑ k : Fin 4, if (decide (k.val < i.val)) == dir k then 2^k.val else 0) % 16,
    Nat.mod_lt _ (by decide)⟩

private theorem offsets : ∀ dir : Fin 4 → Bool, Function.Injective (offset dir) ∧
    ∀ k : Fin 4, (if dir k then offset dir k.castSucc < offset dir k.succ
      else offset dir k.succ < offset dir k.castSucc) := by decide

def blockRole (k : Fin 4) : Fin 5 := if k.val % 2 = 0 then k.succ else k.castSucc
def terminalRole (k : Fin 4) : Fin 5 := if k.val % 2 = 0 then k.castSucc else k.succ

/-- Simultaneous Ramsey selection for all four linker interfaces. The roles in
order are candidate sinks, indominators, through paths, outdominators and candidate
sources. The supplied relation points from the chosen eight vertices to one
terminal; it can independently reverse the tournament for each interface. -/
theorem singleLinkerPattern (h : ℕ) :
    ∃ N : ℕ, ∀ {V : Type} (R : Fin 4 → V → V → Prop)
      (_ : ∀ k a b, a ≠ b → (R k a b ↔ ¬ R k b a))
      (v : Fin 4 → Fin N → Fin 16 → V) (_ : ∀ k i j, i ≠ j → ∀ a b, v k i a ≠ v k j b),
      ∃ (e : Fin 5 × Fin h ↪ Fin N) (A : Fin 4 → Finset (Fin 16)) (b : Fin 4 → Fin 16),
        (∀ k, (A k).card = 8) ∧ ∀ k i j a, a ∈ A k →
          R k (v k (e (blockRole k,i)) a) (v k (e (terminalRole k,j)) (b k)) := by
  classical
  obtain ⟨N,hN⟩ := homogeneousPairs (C := Fin 4 → Fin 16 → Fin 16 → Bool) (16*h)
  refine ⟨N,?_⟩
  intro V R orient v dis
  obtain ⟨g,M,hm⟩ := hN (fun i j k a b => decide (R k (v k i a) (v k j b)))
  have pull k (i j : Fin (16*h)) (lt : i < j) (a b : Fin 16) :
      decide (R k (v k (g i) a) (v k (g j) b)) = M k a b :=
    congrFun (congrFun (congrFun (hm i j lt) k) a) b
  have select (k : Fin 4) : ∃ (forward : Bool) (A : Finset (Fin 16)) (b : Fin 16), A.card = 8 ∧
      ∀ i j, (if forward then i < j else j < i) → ∀ a ∈ A, R k (v k (g i) a) (v k (g j) b) := by
    rcases halfMatrix (m := 8) (by decide) (M k) with ⟨b,hb⟩ | ⟨b,hb⟩
    · obtain ⟨A,hA,sz⟩ := Finset.exists_subset_card_eq hb
      exact ⟨true,A,b,sz,fun i j lt a ha => of_decide_eq_true
        ((pull k i j lt a b).trans (Finset.mem_filter.mp (hA ha)).2)⟩
    · obtain ⟨A,hA,sz⟩ := Finset.exists_subset_card_eq hb
      refine ⟨false,A,b,sz,fun i j lt a ha => (orient k _ _ (dis k _ _ (g.injective.ne (Ne.symm (ne_of_lt lt))) _ _)).2 ?_⟩
      exact of_decide_eq_false ((pull k j i lt b a).trans (Finset.mem_filter.mp (hA ha)).2)
  choose forward A b sz good using select
  let dir (k : Fin 4) := if k.val % 2 = 0 then !(forward k) else forward k
  let rank : Fin 5 ↪ Fin 16 := ⟨offset dir,(offsets dir).1⟩
  let place := (rank.prodMap (Function.Embedding.refl (Fin h))).trans finProdFinEquiv.toEmbedding
  have ordered {a b : Fin 5} (lt : rank a < rank b) (i j : Fin h) : place (a,i) < place (b,j) := by
    change i.val + h*(rank a).val < j.val + h*(rank b).val
    have le := Nat.mul_le_mul_left h (show (rank a).val+1 ≤ (rank b).val from lt)
    rw [Nat.mul_succ] at le
    omega
  refine ⟨place.trans g,A,b,sz,fun k i j a ha => good k _ _ ?_ a ha⟩
  have adj := (offsets dir).2 k
  by_cases even : k.val % 2 = 0 <;> cases hf : forward k <;>
    simp [dir,even,hf,blockRole,terminalRole] at adj ⊢ <;> exact ordered adj _ _

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- Retain half of each family so the uncovered sets are sorted and comparable across families. -/
theorem separateHalves (t : ℕ) (a b : Fin (2*t) → ℕ) :
    ∃ e f : Fin t ↪ Fin (2*t), Antitone (a ∘ e) ∧ Antitone (b ∘ f) ∧
      ((∀ i j, a (e i) ≤ b (f j)) ∨ (∀ i j, b (f j) ≤ a (e i))) := by
  let first : Fin t ↪ Fin (2*t) := ⟨fun i => ⟨i,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun z : Fin (2*t) => z.val) h)⟩
  let last : Fin t ↪ Fin (2*t) := ⟨fun i => ⟨t+i,by omega⟩,fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let lower (s : Fin (2*t) → ℕ) := Fin.revPerm.toEmbedding.trans (first.trans (Tuple.sort s).toEmbedding)
  let upper (s : Fin (2*t) → ℕ) := Fin.revPerm.toEmbedding.trans (last.trans (Tuple.sort s).toEmbedding)
  have decL (s) : Antitone (s ∘ lower s) := by
    intro i j h
    exact Tuple.monotone_sort s (show first j.rev ≤ first i.rev from Fin.rev_le_rev.mpr h)
  have decU (s) : Antitone (s ∘ upper s) := by
    intro i j h
    apply Tuple.monotone_sort s
    exact Nat.add_le_add_left (Fin.rev_le_rev.mpr h : j.rev.val ≤ i.rev.val) t
  have cross (s : Fin (2*t) → ℕ) (i j : Fin t) : s (lower s i) ≤ s (upper s j) := by
    apply Tuple.monotone_sort s
    change i.rev.val ≤ t + j.rev.val
    omega
  by_cases le : ∀ i j, a (lower a i) ≤ b (upper b j)
  · exact ⟨lower a,upper b,decL _,decU _,Or.inl le⟩
  · push Not at le
    obtain ⟨i,j,lt⟩ := le
    exact ⟨upper a,lower b,decU _,decL _,Or.inr (fun l k => (cross b k j).trans (lt.le.trans (cross a i l)))⟩

/-- Choose a sublist by a prescribed set of ranks, preserving the transitive order. -/
theorem selectPositions {V : Type} (p : List V) {n : ℕ} (h : p.length = n) (S : Finset (Fin n)) :
    ∃ q : List V, q.Sublist p ∧ q.length = S.card ∧
      ∀ z ∈ q, ∃ j ∈ S, p[j.val]'(by rw [h]; exact j.isLt) = z := by
  subst n
  let I := S.sort
  let q := I.map (fun i : Fin p.length => p[i.val])
  have ord := S.sortedLT_sort
  refine ⟨q,List.map_getElem_sublist ord.pairwise,by simp [q,I],?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact ⟨j,by simpa [I] using hj,rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T]

omit [DecidableEq V] in
private theorem toTip (D : Dominator T 8 16 128) {x} (h : x ∈ D.d) (hne : x ≠ D.tip) : T x D.tip := by
  have ord := (List.pairwise_append.mp D.last).2.1
  have full := List.dropLast_append_getLast (l := D.d) (show D.d ≠ [] from by
    intro eq; have := D.lengths.2.2.2; simp [eq] at this)
  change D.d.dropLast ++ [D.tip] = D.d at full
  rw [← full,List.mem_append] at h
  exact ord.rel_dropLast_getLast (h.resolve_right (fun hh => hne (List.mem_singleton.mp hh)))

/-- Extend a prelinker path to the prescribed vertices of its two outer blocks. -/
theorem Prelinker.extendPath (H : Prelinker T) (x y : V) (hx : x ∈ H.indom.d) (hy : y ∈ H.outdom.d) :
    ∃ p : List V, p.Nodup ∧ p.IsChain T ∧ p.head? = some x ∧ p.getLast? = some y ∧
      ∀ z ∈ p, z ∈ H.vertices := by
  have xi : x ∈ H.indom.vertices := List.mem_toFinset.mpr (List.mem_append_right _ hx)
  have yo : y ∈ H.outdom.vertices := List.mem_toFinset.mpr (List.mem_append_right _ hy)
  have ne : x ≠ y := fun eq => Finset.disjoint_left.mp H.separate (eq ▸ xi) yo
  have prefixExists : ∃ q : List V, q.Nodup ∧ q.IsChain T ∧ q.head? = some x ∧
      q.getLast? = some H.outdom.tip ∧ ∀ z ∈ q, z = x ∨ z ∈ H.path := by
    by_cases eq : x = H.indom.tip
    · exact ⟨H.path,H.simple,H.directed,eq ▸ H.first,H.last,fun _ h => Or.inr h⟩
    · have fresh : x ∉ H.path := fun h => eq (H.meetsIn _ h xi)
      have ch : (x :: H.path).IsChain T := List.isChain_cons.mpr
        ⟨by simpa [H.first] using toTip H.indom hx eq,H.directed⟩
      have hn : H.path ≠ [] := fun h => by have := H.first; simp [h] at this
      exact ⟨x :: H.path,List.nodup_cons.mpr ⟨fresh,H.simple⟩,ch,rfl,
        by rw [List.getLast?_cons_of_ne_nil hn,H.last],fun _ h => List.mem_cons.mp h⟩
  obtain ⟨q,nd,ch,head,last,sub⟩ := prefixExists
  have mem (z) (hz : z ∈ q) : z ∈ H.vertices := by
    rcases sub z hz with rfl | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ xi)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr h)
  by_cases eq : y = H.outdom.tip
  · exact ⟨q,nd,ch,head,eq ▸ last,mem⟩
  · have fresh : y ∉ q := fun h => (sub _ h).elim (Ne.symm ne) (fun hz => eq (H.meetsOut _ hz yo))
    have edge := toTip H.outdom hy eq
    refine ⟨q ++ [y],List.nodup_append.mpr ⟨nd,by simp,fun u hu v hv e => fresh ((e.trans (List.mem_singleton.mp hv)) ▸ hu)⟩,
      ch.append (by simp) (by simpa [last] using edge),by simp [head],List.getLast?_concat,?_⟩
    intro z hz
    rcases List.mem_append.mp hz with h | h
    · exact mem z h
    · cases List.mem_singleton.mp h
      exact Finset.mem_union_left _ (Finset.mem_union_right _ yo)

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T]

structure Scaffold (T : V → V → Prop) [DecidableRel T] (h : ℕ) (X Z : Finset V) where
  A : Fin h → Dominator T 8 8 8
  B : Fin h → Dominator (fun x y => T y x) 8 8 8
  Q : Fin h → List V
  sink : Fin h → V
  source : Fin h → V
  group : Fin 5 × Fin h → Finset V
  separate : ∀ i j, i ≠ j → Disjoint (group i) (group j)
  inside : ∀ i, group i ⊆ Z
  storedA : ∀ i, (A i).vertices ⊆ group (1,i) ∧ (A i).vertices ⊆ X ∧ (A i).exceptional = X
  storedB : ∀ i, (B i).vertices ⊆ group (3,i) ∧ (B i).vertices ⊆ X ∧ (B i).exceptional = X
  storedQ : ∀ i, (Q i).toFinset ⊆ group (2,i)
  path : ∀ i, Q i ≠ [] ∧ (Q i).Nodup ∧ (Q i).IsChain T
  sinkGroup : ∀ i, sink i ∈ group (0,i)
  sourceGroup : ∀ i, source i ∈ group (4,i)
  sinkRank : ∀ i, HighlyRanked (fun w => (Finset.univ.filter (fun z => T z w)).card) (sink i)
  sourceRank : ∀ i, HighlyRanked (fun w => (Finset.univ.filter (T w)).card) (source i)
  toA : ∀ i j z, z ∈ (A i).a → T (sink j) z
  fromA : ∀ i j z, z ∈ (A i).d → ∀ w ∈ (Q j).head?, T z w
  toB : ∀ i j z, z ∈ (Q j).getLast? → ∀ w ∈ (B i).d, T z w
  fromB : ∀ i j z, z ∈ (B i).a → T z (source j)

private def arm (H : Prelinker T) : Fin 4 → List V :=
  ![H.indom.a,H.indom.d,H.outdom.d,H.outdom.a]

private theorem armLength (H : Prelinker T) (i : Fin 4) : (arm H i).length = 16 := by
  fin_cases i <;> first | exact H.indom.lengths.1 | exact H.indom.lengths.2.2.2 |
    exact H.outdom.lengths.1 | exact H.outdom.lengths.2.2.2

private def pos (H : Prelinker T) (i : Fin 4) (j : Fin 16) : V :=
  (arm H i)[j.val]'(by rw [armLength]; exact j.isLt)

private theorem pos_mem (H : Prelinker T) (i : Fin 4) (j : Fin 16) : pos H i j ∈ arm H i :=
  List.getElem_mem ..

private theorem pos_vertex (H : Prelinker T) (i : Fin 4) (j : Fin 16) : pos H i j ∈ H.vertices := by
  have h := pos_mem H i j
  apply Finset.mem_union_left
  fin_cases i
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (show _ ∈ H.indom.a from h)))))
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_append_right _ h))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_right _ h))
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (show _ ∈ H.outdom.a from h)))))

/-- Extract all four interfaces for one linker from arbitrarily many prelinkers. -/
theorem scaffoldExists (h : ℕ) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
      (_ : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) (X Z : Finset V) (H : Fin N → Prelinker T)
      (_ : ∀ i, (H i).indom.exceptional ⊆ X ∧ (H i).indom.vertices ⊆ X ∧
        (H i).outdom.exceptional ⊆ X ∧ (H i).outdom.vertices ⊆ X ∧ (H i).vertices ⊆ Z)
      (_ : ∀ i j, i ≠ j → Disjoint (H i).vertices (H j).vertices),
      Nonempty (Scaffold T h X Z) := by
  obtain ⟨N,hN⟩ := singleLinkerPattern h
  refine ⟨N,?_⟩
  intro V _ _ T _ ht X Z H hs hd
  let R (k : Fin 4) (x y : V) := if k.val % 2 = 0 then T y x else T x y
  have orient k x y (ne : x ≠ y) : R k x y ↔ ¬R k y x := by
    dsimp only [R]
    split
    · exact ht _ _ ne.symm
    · exact ht _ _ ne
  obtain ⟨e,S,b,sz,arcs⟩ := hN R orient (fun k i => pos (H i) k) (fun k i j ne a b eq =>
    Finset.disjoint_left.mp (hd i j ne) (pos_vertex (H i) k a) (eq ▸ pos_vertex (H j) k b))
  let G (k : Fin 5) (i : Fin h) := H (e (k,i))
  have trim (k : Fin 4) (i : Fin h) := selectPositions (arm (G (blockRole k) i) k) (armLength _ _) (S k)
  choose sub seq len covered using trim
  have chooseA (i : Fin h) := (G 1 i).indom.trim (p' := 8) (sub 0 i) (sub 1 i)
    (seq 0 i) (seq 1 i) ((len 0 i).trans (sz 0)) ((len 1 i).trans (sz 1)) X
    (hs _).1 (hs _).2.1 (by decide)
  have chooseB (i : Fin h) := (G 3 i).outdom.trim (p' := 8) (sub 3 i) (sub 2 i)
    (seq 3 i) (seq 2 i) ((len 3 i).trans (sz 3)) ((len 2 i).trans (sz 2)) X
    (hs _).2.2.1 (hs _).2.2.2.1 (by decide)
  choose A Aa _ _ Ad AX _ As using chooseA
  choose B Ba _ _ Bd BX _ Bs using chooseB
  let tip (k : Fin 4) (i : Fin h) := pos (G (terminalRole k) i) k (b k)
  have path (i : Fin h) := (G 2 i).extendPath (tip 1 i) (tip 2 i) (pos_mem _ _ _) (pos_mem _ _ _)
  choose Q nd ch first last mem using path
  have edge k i j z (hz : z ∈ sub k i) : R k z (tip k j) := by
    obtain ⟨a,ha,eq⟩ := covered k i z hz
    exact eq ▸ arcs k i j a ha
  refine ⟨{
    A := A,B := B,Q := Q,sink := tip 0,source := tip 3,group := fun ij => (H (e ij)).vertices,
    separate := fun i j ne => hd _ _ (e.injective.ne ne),inside := fun i => (hs _).2.2.2.2,
    storedA := fun i => ⟨fun _ hz => Finset.mem_union_left _ (Finset.mem_union_left _ (As i hz)),
      (As i).trans (hs _).2.1,AX i⟩,
    storedB := fun i => ⟨fun _ hz => Finset.mem_union_left _ (Finset.mem_union_right _ (Bs i hz)),
      (Bs i).trans (hs _).2.2.2.1,BX i⟩,
    storedQ := fun i _ hx => mem i _ (List.mem_toFinset.mp hx),
    path := fun i => ⟨fun eq => by have := first i; simp [eq] at this,nd i,ch i⟩,
    sinkGroup := fun i => pos_vertex _ _ _,sourceGroup := fun i => pos_vertex _ _ _,
    sinkRank := fun i => (G 0 i).highIn _ (pos_mem _ _ _),
    sourceRank := fun i => (G 4 i).highOut _ (pos_mem _ _ _),
    toA := fun i j z hz => edge 0 i j z (Aa i ▸ hz),
    fromA := ?_, toB := ?_,
    fromB := fun i j z hz => edge 3 i j z (Ba i ▸ hz) }⟩
  · intro i j z hz w hw
    rw [first j] at hw
    cases Option.mem_some_iff.mp hw
    exact edge 1 i j z (Ad i ▸ hz)
  · intro i j z hz w hw
    rw [last j] at hz
    cases Option.mem_some_iff.mp hz
    exact edge 2 i j w (Bd i ▸ hw)

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} {T : V → V → Prop}

def Connector.vertices [DecidableEq V] {A B : Set V} (C : Connector T A B) :=
  C.five.flatten.toFinset

def Connector.forgetPools {A B : Set V} (C : Connector T A B) : Connector T Set.univ Set.univ where
  five := C.five
  four := C.four
  sizeFive := C.sizeFive
  sizeFour := C.sizeFour
  size := C.size
  distinct := C.distinct
  same := C.same
  starts := C.starts
  ends := C.ends
  paths := C.paths
  terminals := fun p hp => by
    obtain ⟨x,_,y,_,hx,hy,hne⟩ := C.terminals p hp
    exact ⟨x,Set.mem_univ _,y,Set.mem_univ _,hx,hy,hne⟩

/-- Construct disjoint connectors in succession. Each connector may use its own
pool inside the forbidden region Z, while all other vertices it uses lie outside Z. -/
theorem connectorFamily :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
      (_ : ∀ x, ¬ T x x) (_ : ∀ x y, x ≠ y → (T x y ↔ ¬T y x))
      (t : ℕ) (Z : Finset V) (pool : Fin t → Finset V) (v : Fin t → (Fin N × Bool ↪ V))
      (_ : ∀ i j, i ≠ j → Disjoint (pool i) (pool j))
      (_ : ∀ i a, v i a ∈ pool i ∧ v i a ∈ Z)
      (_ : ∀ i j, HighlyRanked (fun w => (Finset.univ.filter (T w)).card) (v i (j,false)))
      (_ : ∀ i j, HighlyRanked (fun w => (Finset.univ.filter (fun z => T z w)).card) (v i (j,true)))
      (_ : 100 ≤ Fintype.card V) (_ : 25*(Z.card+40*t+4*N) ≤ Fintype.card V),
      ∃ (C : Fin t → Connector T Set.univ Set.univ) (U : Finset V), U.card ≤ 40*t ∧
        (∀ i, (C i).vertices ⊆ U ∧ (∀ z ∈ (C i).vertices, z ∈ Z → z ∈ pool i) ∧
          ∀ p ∈ (C i).five, ∃ s d, p.head? = some (v i (s,false)) ∧ p.getLast? = some (v i (d,true))) ∧
        ∀ i j, i ≠ j → Disjoint (C i).vertices (C j).vertices := by
  obtain ⟨N,one⟩ := connectorExists
  refine ⟨N,?_⟩
  intro V _ _ T _ hl ht t Z pool v hd hin src snk hn cap
  have build (k : ℕ) (hk : k ≤ t) (e : Fin k ↪ Fin t) :
      ∃ (C : Fin k → Connector T Set.univ Set.univ) (U : Finset V), U.card ≤ 40*k ∧
        (∀ z ∈ U, z ∈ Z → ∃ j, z ∈ pool (e j)) ∧
        (∀ i, (C i).vertices ⊆ U ∧ (∀ z ∈ (C i).vertices, z ∈ Z → z ∈ pool (e i)) ∧
          ∀ p ∈ (C i).five, ∃ s d, p.head? = some (v (e i) (s,false)) ∧ p.getLast? = some (v (e i) (d,true))) ∧
        ∀ i j, i ≠ j → Disjoint (C i).vertices (C j).vertices := by
    induction k with
    | zero => exact ⟨Fin.elim0,∅,by simp,by simp,fun i => i.elim0,fun i => i.elim0⟩
    | succ k ih =>
      let tail := (Fin.succEmb k).trans e
      obtain ⟨C,U,hU,hUZ,hC,hdis⟩ := ih (by omega) tail
      let F := (Z \ pool (e 0)) ∪ U
      have avoid (a) : v (e 0) a ∉ F := by
        intro haz
        rcases Finset.mem_union.mp haz with haz | haz
        · exact (Finset.mem_sdiff.mp haz).2 (hin _ _).1
        · obtain ⟨j,hj⟩ := hUZ _ haz (hin _ _).2
          exact Finset.disjoint_left.mp (hd (e 0) (tail j) (e.injective.ne (Fin.succ_ne_zero j).symm))
            (hin _ _).1 hj
      have sizeF : 25*(F.card+4*N) ≤ Fintype.card V := by
        have := Finset.card_union_le (Z \ pool (e 0)) U
        have := Finset.card_le_card (Finset.sdiff_subset (s := Z) (t := pool (e 0)))
        dsimp only [F]
        omega
      obtain ⟨c,avoids⟩ := one T hl ht F (v (e 0)) (src _) (snk _) avoid hn sizeF
      let c' := c.forgetPools
      have fresh (z) (hz : z ∈ c'.vertices) : z ∉ F := avoids z (List.mem_toFinset.mp hz)
      have safe (z) (hz : z ∈ c'.vertices) (hZ : z ∈ Z) : z ∈ pool (e 0) := by
        by_contra h
        exact fresh z hz (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hZ,h⟩))
      have cross (j) : Disjoint c'.vertices (C j).vertices := Finset.disjoint_left.mpr
        fun z hz h => fresh z hz (Finset.mem_union_right _ ((hC j).1 h))
      refine ⟨Fin.cons c' C,U ∪ c'.vertices,?_,?_,?_,?_⟩
      · have h := Finset.card_union_le U c'.vertices
        have h' : c'.vertices.card ≤ 40 := (List.toFinset_card_le _).trans c.size
        omega
      · intro z hz hzZ
        rcases Finset.mem_union.mp hz with h | h
        · obtain ⟨j,hj⟩ := hUZ z h hzZ
          exact ⟨j.succ,hj⟩
        · exact ⟨0,safe z h hzZ⟩
      · refine Fin.forall_fin_succ.mpr ⟨⟨Finset.subset_union_right,safe,?_⟩,
          fun i => ⟨(hC i).1.trans Finset.subset_union_left,(hC i).2⟩⟩
        intro p hp
        obtain ⟨_,⟨s,rfl⟩,_,⟨d,rfl⟩,hs,hd,_⟩ := c.terminals p hp
        exact ⟨s,d,hs,hd⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · exact fun h => (h rfl).elim
        · exact fun _ => cross _
        · exact fun _ => (cross _).symm
        · exact fun h => hdis _ _ (fun eq => h (congrArg Fin.succ eq))
  obtain ⟨C,U,hU,_,hC,hd'⟩ := build t le_rfl (Function.Embedding.refl _)
  exact ⟨C,U,hU,hC,hd'⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T]

def Dominator.enlarge {m M p} (D : Dominator T m M p) (Y : Finset V) (h : D.exceptional ⊆ Y) :
    Dominator T m M p :=
  { D with exceptional := Y, covers := fun z hz => D.covers z (fun he => hz (h he)) }

/-- Assemble one t-linker in a prelinker region. The only additional vertices
are those of the t connectors, at most forty vertices per connector. -/
theorem singleLinkerConstruction (t : ℕ) :
    ∃ N reserve : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
      (_ : ∀ v, ¬ T v v) (_ : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (X Z : Finset V)
      (H : Fin N → Prelinker T)
      (_ : ∀ i, (H i).indom.exceptional ⊆ X ∧ (H i).indom.vertices ⊆ X ∧
        (H i).outdom.exceptional ⊆ X ∧ (H i).outdom.vertices ⊆ X ∧ (H i).vertices ⊆ Z)
      (_ : ∀ i j, i ≠ j → Disjoint (H i).vertices (H j).vertices)
      (_ : 100 ≤ Fintype.card V) (_ : 25*(Z.card + reserve) ≤ Fintype.card V),
      ∃ (U : Finset V) (L : Linker T t (X ∪ U)), U.card ≤ 40*t ∧ L.vertices ⊆ Z ∪ U := by
  obtain ⟨n,pack⟩ := connectorFamily
  let h := 5*t+t*n
  obtain ⟨N,sc⟩ := scaffoldExists h
  refine ⟨N,40*t+4*n,?_⟩
  intro V _ _ T _ hl ht X Z H hs hd hn cap
  obtain ⟨D⟩ := sc T ht X Z H hs hd
  let pidx : Fin (5*t) ↪ Fin h := Fin.castLEEmb (by dsimp [h]; omega)
  let didx : Fin (2*t) ↪ Fin h := Fin.castLEEmb (by dsimp [h]; omega)
  let ix : (Fin t × Fin n) ↪ Fin h := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by dsimp [h]; omega))
  let role : Bool → Fin 5 := fun b => if b then 0 else 4
  have rinj : Function.Injective role := by decide
  let addr (i : Fin t) (z : Fin n × Bool) : Fin 5 × Fin h := (role z.2,ix (i,z.1))
  have addrEq {i j z w} (eq : addr i z = addr j w) : i = j ∧ z = w := by
    have eq' := ix.injective (congrArg Prod.snd eq)
    exact ⟨congrArg Prod.fst eq',Prod.ext (congrArg Prod.snd eq') (rinj (congrArg Prod.fst eq))⟩
  let get (i : Fin t) (z : Fin n × Bool) := if z.2 then D.sink (ix (i,z.1)) else D.source (ix (i,z.1))
  have whereGet i (z : Fin n × Bool) : get i z ∈ D.group (addr i z) := by
    rcases z with ⟨j,b⟩
    cases b
    · exact D.sourceGroup _
    · exact D.sinkGroup _
  have groupEq {g f z} (hg : z ∈ D.group g) (hf : z ∈ D.group f) : g = f := by
    by_contra ne
    exact Finset.disjoint_left.mp (D.separate g f ne) hg hf
  let v (i : Fin t) : Fin n × Bool ↪ V := ⟨get i,fun a b eq => (addrEq (groupEq (whereGet i a) (eq ▸ whereGet i b))).2⟩
  let pool (i : Fin t) := Finset.univ.biUnion (fun z => D.group (addr i z))
  have inPool {i z} (hz : z ∈ pool i) : ∃ a, z ∈ D.group (addr i a) := by
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hz
    exact ⟨a,ha⟩
  have disPool i j (ne : i ≠ j) : Disjoint (pool i) (pool j) := by
    refine Finset.disjoint_left.mpr fun z hi hj => ?_
    obtain ⟨a,ha⟩ := inPool hi
    obtain ⟨b,hb⟩ := inPool hj
    exact ne (addrEq (groupEq ha hb)).1
  obtain ⟨C,U,hU,hC,cd⟩ := pack T hl ht t Z pool v disPool
    (fun i z => ⟨Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,whereGet i z⟩,D.inside _ (whereGet i z)⟩)
    (fun _ _ => D.sourceRank _) (fun _ _ => D.sinkRank _) hn (by omega)
  obtain ⟨ai,bi,asc,bsc,comp⟩ := separateHalves t (fun i => (D.A (didx i)).uncovered.card)
    (fun i => (D.B (didx i)).uncovered.card)
  let a := ai.trans didx
  let b := bi.trans didx
  let A (i : Fin t) := (D.A (a i)).enlarge (X ∪ U) (by rw [(D.storedA _).2.2]; exact Finset.subset_union_left)
  let B (i : Fin t) := (D.B (b i)).enlarge (X ∪ U) (by rw [(D.storedB _).2.2]; exact Finset.subset_union_left)
  let P : LinkerParts T t := ⟨A,B,C,fun i => D.Q (pidx i)⟩
  have term (i) (p) (hp : p ∈ (C i).five) := (hC i).2.2 p hp
  have noC {i j w z} (hc : z ∈ (C i).vertices) (hg : z ∈ D.group (j,w))
      (h₀ : j ≠ 0) (h₄ : j ≠ 4) : False := by
    obtain ⟨⟨s,d⟩,hmem⟩ := inPool ((hC i).2.1 z hc (D.inside _ hg))
    have eq := congrArg Prod.fst (groupEq hg hmem)
    cases d
    · exact h₄ eq
    · exact h₀ eq
  have dA (i : Fin t) : (A i).vertices ⊆ D.group (1,a i) := (D.storedA _).1
  have dB (i : Fin t) : (B i).vertices ⊆ D.group (3,b i) := (D.storedB _).1
  have dQ (i : Fin (5*t)) : (D.Q (pidx i)).toFinset ⊆ D.group (2,pidx i) := D.storedQ _
  have disP (i j : LinkerIndex t) (ne : i ≠ j) : Disjoint (P.part i) (P.part j) := by
    refine Finset.disjoint_left.mpr fun z hi hj => ?_
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j)
    · exact ne (by rw [a.injective (congrArg Prod.snd (groupEq (dA i hi) (dA j hj)))])
    · exact (by decide : (1 : Fin 5) ≠ 3) (congrArg Prod.fst (groupEq (dA i hi) (dB j hj)))
    · exact noC hj (dA i hi) (by decide) (by decide)
    · exact (by decide : (1 : Fin 5) ≠ 2) (congrArg Prod.fst (groupEq (dA i hi) (dQ j hj)))
    · exact (by decide : (3 : Fin 5) ≠ 1) (congrArg Prod.fst (groupEq (dB i hi) (dA j hj)))
    · exact ne (by rw [b.injective (congrArg Prod.snd (groupEq (dB i hi) (dB j hj)))])
    · exact noC hj (dB i hi) (by decide) (by decide)
    · exact (by decide : (3 : Fin 5) ≠ 2) (congrArg Prod.fst (groupEq (dB i hi) (dQ j hj)))
    · exact noC hi (dA j hj) (by decide) (by decide)
    · exact noC hi (dB j hj) (by decide) (by decide)
    · exact Finset.disjoint_left.mp (cd i j (fun eq => ne (eq ▸ rfl))) hi hj
    · exact noC hi (dQ j hj) (by decide) (by decide)
    · exact (by decide : (2 : Fin 5) ≠ 1) (congrArg Prod.fst (groupEq (dQ i hi) (dA j hj)))
    · exact (by decide : (2 : Fin 5) ≠ 3) (congrArg Prod.fst (groupEq (dQ i hi) (dB j hj)))
    · exact noC hj (dQ i hi) (by decide) (by decide)
    · exact ne (by rw [pidx.injective (congrArg Prod.snd (groupEq (dQ i hi) (dQ j hj)))])
  refine ⟨U,{
    toLinkerParts := P,disjoint := disP,
    inException := fun i => ⟨rfl,(D.storedA _).2.1.trans Finset.subset_union_left⟩,
    outException := fun i => ⟨rfl,(D.storedB _).2.1.trans Finset.subset_union_left⟩,
    connectorException := fun i => (hC i).1.trans Finset.subset_union_right,
    through := fun _ => D.path _, inOrder := asc,outOrder := bsc,comparison := comp,
    fromSink := ?_,toSource := ?_,toPath := fun i j => D.fromA _ _,fromPath := fun i j => D.toB _ _ },hU,?_⟩
  · intro i j p hp z hz w hw
    obtain ⟨s,d,_,last⟩ := term j p hp
    rw [last] at hz
    cases Option.mem_some_iff.mp hz
    exact D.toA _ _ _ hw
  · intro i j p hp z hz w hw
    obtain ⟨s,d,head,_⟩ := term j p hp
    rw [head] at hw
    cases Option.mem_some_iff.mp hw
    exact D.fromB _ _ _ hz
  · intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    rcases i with (i | i) | (i | i)
    · exact Finset.mem_union_left _ (D.inside _ (dA i hi))
    · exact Finset.mem_union_left _ (D.inside _ (dB i hi))
    · exact Finset.mem_union_right _ ((hC i).1 hi)
    · exact Finset.mem_union_left _ (D.inside _ (dQ i hi))

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T]
variable {X : Finset V} {s t : ℕ}

private def subIndex (a b c : Fin t ↪ Fin s) (q : Fin (5*t) ↪ Fin (5*s)) :
    LinkerIndex t ↪ LinkerIndex s := (a.sumMap b).sumMap (c.sumMap q)

/-- Select independently indexed subfamilies of all four kinds of component. -/
def Linker.restrict (L : Linker T s X) (a b c : Fin t ↪ Fin s) (q : Fin (5*t) ↪ Fin (5*s))
    (ma : Monotone a) (mb : Monotone b) : Linker T t X := by
  let P : LinkerParts T t := ⟨L.indom ∘ a,L.outdom ∘ b,L.connector ∘ c,L.path ∘ q⟩
  have parts (i : LinkerIndex t) : P.part i = L.part (subIndex a b c q i) := by
    rcases i with (_ | _) | (_ | _) <;> rfl
  exact {
    toLinkerParts := P,disjoint := fun i j h => by rw [parts,parts]; exact L.disjoint _ _ ((subIndex a b c q).injective.ne h),
    inException := fun _ => L.inException _,outException := fun _ => L.outException _,
    connectorException := fun _ => L.connectorException _,through := fun _ => L.through _,
    inOrder := L.inOrder.comp_monotone ma,outOrder := L.outOrder.comp_monotone mb,
    comparison := L.comparison.imp (fun h i j => h (a i) (b j)) (fun h i j => h (a i) (b j)),
    fromSink := fun i j => L.fromSink (a i) (c j),toSource := fun i j => L.toSource (b i) (c j),
    toPath := fun i j => L.toPath (a i) (q j),fromPath := fun i j => L.fromPath (b i) (q j) }

private theorem bigLinker (s : ℕ) :
    ∃ f M : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
      (_ : ∀ v, ¬T v v) (_ : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
      (_ : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T f),
      ∃ X : Finset V, X.card ≤ M ∧ Nonempty (Linker T s X) := by
  obtain ⟨N,margin,one⟩ := singleLinkerConstruction s
  obtain ⟨g,M,hg⟩ := prelinkerClaim N margin
  refine ⟨g+100,M+40*s,?_⟩
  intro V _ _ T _ hl ht hc
  have h' : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T g :=
    ⟨by have := hc.1; omega,fun S h => hc.2 S (by omega)⟩
  obtain ⟨H,X,Z,hx,hz,_,hH,hd⟩ := hg T hl ht h'
  obtain ⟨U,L,hu,_⟩ := one T hl ht X Z H hH hd (by have := hc.1; omega) (by omega)
  exact ⟨X ∪ U,(Finset.card_union_le _ _).trans (Nat.add_le_add hx hu),⟨L⟩⟩

/-- Every sufficiently highly connected tournament has k disjoint t-linkers
with a common bounded exceptional set. Both bounds depend only on k and t. -/
theorem linkerExistence (k t : ℕ) :
    ∃ f M : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (T : V → V → Prop) [DecidableRel T]
      (_ : ∀ v, ¬T v v) (_ : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
      (_ : OMA.S_opg_edge_disjoint_hamilton_cycles.IsStronglyConnectedOfOrder T f),
      ∃ (X : Finset V) (L : Fin k → Linker T t X), X.card ≤ M ∧
        ∀ i j, i ≠ j → Disjoint (L i).vertices (L j).vertices := by
  obtain ⟨f,M,hf⟩ := bigLinker (k*t)
  refine ⟨f,M,?_⟩
  intro V _ _ T _ hl ht hc
  obtain ⟨X,hX,⟨L⟩⟩ := hf T hl ht hc
  let group {n : ℕ} (i : Fin k) : Fin n ↪ Fin (k*n) :=
    ⟨fun j => finProdFinEquiv (i,j),fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩
  have mono {n} (i : Fin k) : Monotone (group (n := n) i) :=
    fun _ _ h => Nat.add_le_add_right h _
  let cast := finCongr (show k*(5*t) = 5*(k*t) by ring)
  let q (i : Fin k) := (group i).trans cast.toEmbedding
  let P (i : Fin k) := L.restrict (group i) (group i) (group i) (q i) (mono i) (mono i)
  refine ⟨X,P,hX,?_⟩
  intro i j hne
  refine Finset.disjoint_left.mpr fun z hi hj => ?_
  obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp hj
  let place (i : Fin k) := subIndex (group i) (group i) (group i) (q i)
  have eq (i) (w) : (P i).part w = L.part (place i w) := by
    rcases w with (_ | _) | (_ | _) <;> rfl
  rw [eq] at hu hv
  have collision : place i u = place j v := by
    by_contra h
    exact Finset.disjoint_left.mp (L.disjoint _ _ h) hu hv
  have different {n} (a b : Fin n) : group i a ≠ group j b :=
    fun h => hne (congrArg Prod.fst (finProdFinEquiv.injective h))
  rcases u with (u | u) | (u | u) <;> rcases v with (v | v) | (v | v) <;>
    simp [place,subIndex,Function.Embedding.sumMap] at collision
  all_goals first | exact different _ _ collision | exact different _ _ (cast.injective collision)

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [DecidableEq V] {T : V → V → Prop}

structure PathCover (T : V → V → Prop) (S : Finset V) (n : ℕ) where
  path : Fin n → List V
  simple : ∀ i, (path i).Nodup
  chain : ∀ i, (path i).IsChain T
  partition : ∀ z, z ∈ S ↔ ∃ i, z ∈ path i
  disjoint : ∀ i j, i ≠ j → ∀ z ∈ path i, z ∉ path j

private def atPath (Q : List (List V)) {n : ℕ} (sz : Q.length = n) (i : Fin n) :=
  Q[i.val]'(by rw [sz]; exact i.isLt)

private def indexCover {S : Finset V} {n : ℕ} (Q : List (List V)) (sz : Q.length = n)
    (nd : Q.flatten.Nodup) (chain : ∀ p ∈ Q, p.IsChain T)
    (mem : ∀ z, z ∈ Q.flatten ↔ z ∈ S) : PathCover T S n where
  path := atPath Q sz
  simple i := (List.nodup_flatten.mp nd).1 _ (List.getElem_mem ..)
  chain i := chain _ (List.getElem_mem ..)
  partition z := by
    rw [← mem,List.mem_flatten]
    constructor
    · rintro ⟨p,hp,hz⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
      exact ⟨⟨i,by omega⟩,hz⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,List.getElem_mem ..,hi⟩
  disjoint i j ne := by
    have pair {i j : Fin n} (lt : i < j) : List.Disjoint (atPath Q sz i) (atPath Q sz j) :=
      List.pairwise_iff_getElem.mp (List.nodup_flatten.mp nd).2 _ _ (by rw [sz]; exact i.isLt)
        (by rw [sz]; exact j.isLt) lt
    exact List.disjoint_left.mp ((lt_or_gt_of_ne ne).elim (fun h => pair h) (fun h => (pair h).symm))

/-- Select a five-path cover of the four ordered blocks, with an optional prescribed start. -/
theorem Dominator.pathCover [Fintype V] [DecidableRel T] {p : ℕ} (D : Dominator T 8 8 p)
    (start : Option V) (inside : ∀ x ∈ start, x ∈ D.vertices) :
    ∃ C : PathCover T D.vertices 5,
      (∀ i, ∃ y ∈ D.d, (C.path i).getLast? = some y) ∧
      (∀ i, (start = none ∨ i ≠ 0) → ∃ x ∈ D.a, (C.path i).head? = some x) ∧
      (∀ x ∈ start, (C.path 0).head? = some x) := by
  obtain ⟨g,arc,range,first,last⟩ := D.grid
  have chooseCell : ∃ x : Option BlockVertex, x.map g = start := by
    cases start with
    | none => exact ⟨none,rfl⟩
    | some v =>
      obtain ⟨c,rfl⟩ := (range v).mp (inside v rfl)
      exact ⟨some c,rfl⟩
  obtain ⟨x,rfl⟩ := chooseCell
  obtain ⟨Q,sz,nd,mem,hq,starts,special⟩ := dominatorPathPartition g arc x
  let C := indexCover Q sz nd (fun p hp => (hq p hp).1) (fun z => (mem z).trans (range z).symm)
  refine ⟨C,?_,?_,?_⟩
  · intro i
    obtain ⟨j,hj⟩ := (hq (C.path i) (List.getElem_mem ..)).2
    exact ⟨_,last j,hj⟩
  · intro i hi
    have membership : C.path i ∈ (if x.isSome then Q.tail else Q) := by
      cases x with
      | none => exact List.getElem_mem ..
      | some c =>
        have ne := hi.resolve_left (by simp)
        obtain ⟨i,hi⟩ := i
        cases i with
        | zero => exact (ne rfl).elim
        | succ i =>
          change Q[i+1] ∈ Q.tail
          exact List.getElem_tail (l := Q) (i := i) (by simp [sz]; omega) ▸ List.getElem_mem ..
    obtain ⟨j,hj⟩ := starts (C.path i) membership
    exact ⟨_,first j,hj⟩
  · cases x with
    | none => simp
    | some c =>
      intro v hv
      cases hv
      obtain ⟨q,_,hhead,hq⟩ := special c rfl
      change (atPath Q sz 0).head? = _
      have eq : atPath Q sz 0 = q := by
        rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at hhead
        exact Option.some.inj hhead
      exact eq ▸ hq

def PathCover.reindex {S : Finset V} {n} (C : PathCover T S n) (e : Equiv.Perm (Fin n)) :
    PathCover T S n where
  path i := C.path (e i)
  simple i := C.simple _
  chain i := C.chain _
  partition z := (C.partition z).trans ⟨fun ⟨i,h⟩ => ⟨e.symm i,by simpa using h⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩
  disjoint i j h := C.disjoint _ _ (e.injective.ne h)

def PathCover.reverse {S : Finset V} {n} (C : PathCover (fun x y => T y x) S n) :
    PathCover T S n where
  path i := (C.path i).reverse
  simple i := by simpa using C.simple i
  chain i := List.isChain_reverse.mpr (C.chain i)
  partition z := by simpa using C.partition z
  disjoint i j ne z hz hz' := C.disjoint i j ne z (List.mem_reverse.mp hz) (List.mem_reverse.mp hz')

def Connector.TerminalsAgree {A B : Set V} (C : Connector T A B) (p : List V) : Prop :=
  (∃ q ∈ C.five, p.head? = q.head?) ∧ (∃ q ∈ C.five, p.getLast? = q.getLast?)

theorem Connector.coverFour {A B : Set V} (C : Connector T A B) :
    ∃ P : PathCover T C.vertices 4, ∀ i, C.TerminalsAgree (P.path i) := by
  let P := indexCover C.four C.sizeFour (C.same.nodup_iff.mpr C.distinct)
    (fun p hp => C.paths p (List.mem_append_left _ hp))
    (fun z => C.same.mem_iff.trans List.mem_toFinset.symm)
  refine ⟨P,fun i => ?_⟩
  have lift (f : List V → Option V) (eq : C.four.map f = (C.five.map f).take 4) :
      ∃ q ∈ C.five, f (P.path i) = f q := by
    have h : f (P.path i) ∈ C.four.map f := List.mem_map_of_mem (List.getElem_mem ..)
    rw [eq] at h
    obtain ⟨q,hq,he⟩ := List.mem_map.mp (List.mem_of_mem_take h)
    exact ⟨q,hq,he.symm⟩
  exact ⟨lift _ C.starts,lift _ C.ends⟩

theorem Connector.coverFive {A B : Set V} (C : Connector T A B) {y : V}
    (hy : ∃ q ∈ C.five, q.getLast? = some y) :
    ∃ P : PathCover T C.vertices 5, (∀ i, C.TerminalsAgree (P.path i)) ∧
      (P.path 4).getLast? = some y := by
  let Q := indexCover C.five C.sizeFive C.distinct (fun _ h => C.paths _ (List.mem_append_right _ h))
    (fun _ => List.mem_toFinset.symm)
  obtain ⟨q,hq,hy⟩ := hy
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hq
  let idx : Fin 5 := ⟨j,by have := C.sizeFive; omega⟩
  let e := Equiv.swap (4 : Fin 5) idx
  refine ⟨Q.reindex e,fun i => ?_,?_⟩
  · have hm : Q.path (e i) ∈ C.five := List.getElem_mem ..
    exact ⟨⟨_,hm,rfl⟩,⟨_,hm,rfl⟩⟩
  · change (Q.path (Equiv.swap (4 : Fin 5) idx 4)).getLast? = _
    rw [Equiv.swap_apply_left]
    exact hy

end Thomassen.Linkers


namespace Thomassen.Linkers

/-- Glue disjoint, nonempty directed paths in a specified order. -/
theorem joinInOrder {V J : Type} {T : V → V → Prop} {E : J → J → Prop}
    (p : J → List V) (order : List J) (first last : J)
    (hfirst : order.head? = some first) (hlast : order.getLast? = some last)
    (unique : order.Nodup) (all : ∀ j, j ∈ order) (edges : order.IsChain E)
    (simple : ∀ j, (p j).Nodup) (directed : ∀ j, (p j).IsChain T)
    (inhabited : ∀ j, p j ≠ []) (dis : ∀ i j, i ≠ j → ∀ z ∈ p i, z ∉ p j)
    (join : ∀ i j, E i j → ∀ x ∈ (p i).getLast?, ∀ y ∈ (p j).head?, T x y) :
    ∃ l : List V, l.Nodup ∧ l.IsChain T ∧ l.head? = (p first).head? ∧
      l.getLast? = (p last).getLast? ∧ ∀ z, z ∈ l ↔ ∃ j, z ∈ p j := by
  refine ⟨order.flatMap p,List.nodup_flatMap.mpr ⟨fun j _ => simple j,
    unique.imp (fun {i j} h => List.disjoint_left.mpr (dis i j h))⟩,?_,?_,?_,?_⟩
  · have nonempty : [] ∉ order.map p := by
      rintro h
      obtain ⟨j,_,hj⟩ := List.mem_map.mp h
      exact inhabited j hj
    apply (List.isChain_flatten nonempty).2
    constructor
    · rintro _ hm
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
      exact directed j
    · exact List.isChain_map_of_isChain p join edges
  · obtain ⟨l,he⟩ := List.head?_eq_some_iff.mp hfirst
    rw [he,List.flatMap_cons,List.head?_append_of_ne_nil _ (inhabited first)]
  · obtain ⟨l,he⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [he,List.flatMap_append,List.flatMap_singleton,List.getLast?_append_of_ne_nil _ (inhabited last)]
  · intro z
    simp [all]

abbrev Fragment (q : ℕ) := (Fin 5 ⊕ Fin 5) ⊕ (Fin 5 ⊕ Fin q)

private def traversal (q : ℕ) : List (Fragment q) :=
  (List.finRange 5).flatMap fun i =>
    [.inl (.inl i),.inl (.inr i),.inr (.inl i)] ++
      (if h : i.val < q then [.inr (.inr ⟨i.val,h⟩)] else [])

private def exitFragment (q : ℕ) : Fragment q :=
  if h : 4 < q then .inr (.inr ⟨4,h⟩) else .inr (.inl 4)

private def nextFragment {q} : Fragment q → Fragment q → Bool
  | .inl (.inl _), .inl (.inr _) => true
  | .inl (.inr _), .inr (.inl _) => true
  | .inr (.inl i), .inr (.inr _) => decide (q = 5 ∨ i ≠ 4)
  | .inr (.inr _), .inl (.inl i) => decide (i ≠ 0)
  | _, _ => false

private def traversalCorrect (q : ℕ) : Prop :=
  let l := traversal q
  l.head? = some (.inl (.inl 0)) ∧ l.getLast? = some (exitFragment q) ∧ l.Nodup ∧
    (∀ i : Fragment q, i ∈ l) ∧ l.IsChain (fun i j => nextFragment i j = true)

private instance (q : ℕ) : Decidable (traversalCorrect q) := by
  dsimp only [traversalCorrect]
  let _ : DecidablePred (fun i : Fragment q => i ∈ traversal q) := fun i => decidable_of_iff (i ∈ (traversal q).toFinset) List.mem_toFinset
  let _ : DecidableRel (fun i j : Fragment q => nextFragment i j = true) := fun _ _ => inferInstance
  infer_instance

private theorem traversal_correct (q : ℕ) (hq : q = 4 ∨ q = 5) : traversalCorrect q := by
  rcases hq with rfl | rfl <;> decide

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T] {X : Finset V}

private def owner {q} : Fragment q → LinkerIndex 1
  | .inl (.inl _) => .inl (.inl 0)
  | .inl (.inr i) => .inr (.inr i)
  | .inr (.inl _) => .inl (.inr 0)
  | .inr (.inr _) => .inr (.inl 0)

private theorem traverseOne (L : Linker T 1 X) {x y : V} (q : ℕ) (hq : q = 4 ∨ q = 5)
    (A : PathCover T (L.indom 0).vertices 5) (B : PathCover T (L.outdom 0).vertices 5)
    (C : PathCover T (L.connector 0).vertices q)
    (cc : ∀ i, (L.connector 0).TerminalsAgree (C.path i))
    (aStart : (A.path 0).head? = some x)
    (aFirst : ∀ i, i ≠ 0 → ∃ w ∈ (L.indom 0).a, (A.path i).head? = some w)
    (aLast : ∀ i, ∃ w ∈ (L.indom 0).d, (A.path i).getLast? = some w)
    (bFirst : ∀ i, ∃ w ∈ (L.outdom 0).d, (B.path i).head? = some w)
    (bLast : ∀ i, (q = 5 ∨ i ≠ 4) → ∃ w ∈ (L.outdom 0).a, (B.path i).getLast? = some w)
    (endB : q = 4 → (B.path 4).getLast? = some y)
    (endC : ∀ h : 4 < q, (C.path ⟨4,h⟩).getLast? = some y) :
    ∃ l : List V, l.Nodup ∧ l.IsChain T ∧ l.head? = some x ∧ l.getLast? = some y ∧
      ∀ z, z ∈ l ↔ z ∈ L.vertices := by
  let p : Fragment q → List V
    | .inl (.inl i) => A.path i
    | .inl (.inr i) => L.path i
    | .inr (.inl i) => B.path i
    | .inr (.inr i) => C.path i
  have sub i (z) (hz : z ∈ p i) : z ∈ L.part (owner i) := by
    rcases i with (i | i) | (i | i)
    · exact (A.partition z).2 ⟨i,hz⟩
    · exact List.mem_toFinset.mpr hz
    · exact (B.partition z).2 ⟨i,hz⟩
    · exact (C.partition z).2 ⟨i,hz⟩
  have separate i j (ne : i ≠ j) (z) (hi : z ∈ p i) (hj : z ∈ p j) : False := by
    by_cases eq : owner i = owner j
    · rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> simp [owner] at eq
      · exact A.disjoint i j (fun h => ne (h ▸ rfl)) _ hi hj
      · exact ne (eq ▸ rfl)
      · exact B.disjoint i j (fun h => ne (h ▸ rfl)) _ hi hj
      · exact C.disjoint i j (fun h => ne (h ▸ rfl)) _ hi hj
    · exact Finset.disjoint_left.mp (L.disjoint _ _ eq) (sub _ _ hi) (sub _ _ hj)
  have nonempty (i) : p i ≠ [] := by
    rcases i with (i | i) | (i | i)
    · obtain ⟨w,_,hw⟩ := aLast i
      exact fun eq => by change A.path i = [] at eq; simp [eq] at hw
    · exact (L.through _).1
    · obtain ⟨w,_,hw⟩ := bFirst i
      exact fun eq => by change B.path i = [] at eq; simp [eq] at hw
    · obtain ⟨r,hr,he⟩ := (cc i).1
      obtain ⟨w,_,_,_,hw,_,_⟩ := (L.connector 0).terminals r hr
      exact fun eq => by change C.path i = [] at eq; simp [eq,hw] at he
  have edge i j (he : nextFragment i j = true) :
      ∀ u ∈ (p i).getLast?, ∀ v ∈ (p j).head?, T u v := by
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;> simp [nextFragment] at he
    · intro u hu v hv
      obtain ⟨w,hw,eq⟩ := aLast i
      change u ∈ (A.path i).getLast? at hu
      rw [eq] at hu
      cases Option.mem_some_iff.mp hu
      exact L.toPath 0 j _ hw _ hv
    · intro u hu v hv
      obtain ⟨w,hw,eq⟩ := bFirst j
      change v ∈ (B.path j).head? at hv
      rw [eq] at hv
      cases Option.mem_some_iff.mp hv
      exact L.fromPath 0 i _ hu _ hw
    · intro u hu v hv
      obtain ⟨w,hw,eq⟩ := bLast i he
      change u ∈ (B.path i).getLast? at hu
      rw [eq] at hu
      cases Option.mem_some_iff.mp hu
      obtain ⟨r,hr,hh⟩ := (cc j).1
      exact L.toSource 0 0 r hr _ hw _ (hh ▸ hv)
    · intro u hu v hv
      obtain ⟨w,hw,eq⟩ := aFirst j he
      change v ∈ (A.path j).head? at hv
      rw [eq] at hv
      cases Option.mem_some_iff.mp hv
      obtain ⟨r,hr,hh⟩ := (cc i).2
      exact L.fromSink 0 0 r hr _ (hh ▸ hu) _ hw
  obtain ⟨first,last,nd,all,edges⟩ := traversal_correct q hq
  have simpP i : (p i).Nodup := by
    rcases i with (i | i) | (i | i)
    exacts [A.simple i,(L.through _).2.1,B.simple i,C.simple i]
  have chain i : (p i).IsChain T := by
    rcases i with (i | i) | (i | i)
    exacts [A.chain i,(L.through _).2.2,B.chain i,C.chain i]
  obtain ⟨l,simple,directed,start,finish,mem⟩ := joinInOrder p _ _ _ first last nd all edges
    simpP chain nonempty separate edge
  refine ⟨l,simple,directed,start.trans aStart,finish.trans ?_,?_⟩
  · unfold exitFragment
    split
    · exact endC _
    · exact endB (by omega)
  · intro z
    rw [mem]
    constructor
    · rintro ⟨i,hi⟩
      exact Finset.mem_biUnion.mpr ⟨owner i,Finset.mem_univ _,sub i z hi⟩
    · intro hz
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
      rcases j with (j | j) | (j | j)
      · obtain rfl := Subsingleton.elim j 0
        obtain ⟨i,hi⟩ := (A.partition z).1 hj
        exact ⟨.inl (.inl i),hi⟩
      · obtain rfl := Subsingleton.elim j 0
        obtain ⟨i,hi⟩ := (B.partition z).1 hj
        exact ⟨.inr (.inl i),hi⟩
      · obtain rfl := Subsingleton.elim j 0
        obtain ⟨i,hi⟩ := (C.partition z).1 hj
        exact ⟨.inr (.inr i),hi⟩
      · exact ⟨.inl (.inr j),List.mem_toFinset.mp hj⟩

/-- A one-linker has a spanning path from any indominator vertex to any
outdominator vertex or any connector sink. -/
theorem oneLinkerHamiltonicity (L : Linker T 1 X) {x y : V} (hx : x ∈ (L.indom 0).vertices)
    (hy : y ∈ (L.outdom 0).vertices ∨ ∃ p ∈ (L.connector 0).five, p.getLast? = some y) :
    ∃ l : List V, l.Nodup ∧ l.IsChain T ∧ l.head? = some x ∧ l.getLast? = some y ∧
      ∀ z, z ∈ l ↔ z ∈ L.vertices := by
  obtain ⟨A,aLast,aFirst,aStart⟩ := (L.indom 0).pathCover (some x) (by simpa using hx)
  rcases hy with hy | hy
  · obtain ⟨B,bLast,bFirst,bStart⟩ := (L.outdom 0).pathCover (some y) (by simpa using hy)
    obtain ⟨C,cc⟩ := (L.connector 0).coverFour
    let B' := B.reverse.reindex Fin.revPerm
    refine traverseOne L 4 (Or.inl rfl) A B' C cc (aStart x rfl)
      (fun i h => aFirst i (Or.inr h)) aLast ?_ ?_ ?_ (by omega)
    · intro i
      obtain ⟨z,hz,eq⟩ := bLast i.rev
      exact ⟨z,hz,by change (B.path i.rev).reverse.head? = _; simpa using eq⟩
    · intro i h
      have ne : i.rev ≠ 0 := by
        have hi : i ≠ 4 := h.resolve_left (by decide)
        exact (show ∀ j : Fin 5, j ≠ 4 → j.rev ≠ 0 by decide) i hi
      obtain ⟨z,hz,eq⟩ := bFirst i.rev (Or.inr ne)
      exact ⟨z,hz,by change (B.path i.rev).reverse.getLast? = _; simpa using eq⟩
    · intro _
      change (B.path 0).reverse.getLast? = _
      simpa using bStart y rfl
  · obtain ⟨B,bLast,bFirst,_⟩ := (L.outdom 0).pathCover none (by simp)
    obtain ⟨C,cc,last⟩ := (L.connector 0).coverFive hy
    refine traverseOne L 5 (Or.inr rfl) A B.reverse C cc (aStart x rfl)
      (fun i h => aFirst i (Or.inr h)) aLast ?_ ?_ (by omega) (fun _ => last)
    · intro i
      obtain ⟨z,hz,eq⟩ := bLast i
      exact ⟨z,hz,by simpa [PathCover.reverse] using eq⟩
    · intro i _
      obtain ⟨z,hz,eq⟩ := bFirst i (Or.inl rfl)
      exact ⟨z,hz,by simpa [PathCover.reverse] using eq⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T] {X : Finset V}

/-- A t-linker contains a spanning directed path between an arbitrary indominator
vertex and an arbitrary outdominator vertex. -/
theorem linkerHamiltonicity {t : ℕ} (L : Linker T t X) (i j : Fin t) {x y : V}
    (hx : x ∈ (L.indom i).vertices) (hy : y ∈ (L.outdom j).vertices) :
    ∃ l : List V, l.Nodup ∧ l.IsChain T ∧ l.head? = some x ∧ l.getLast? = some y ∧
      ∀ z, z ∈ l ↔ z ∈ L.vertices := by
  classical
  cases t with
  | zero => exact i.elim0
  | succ n =>
    let top := Fin.last n
    let a := Equiv.swap (0 : Fin (n+1)) i
    let b := Equiv.swap top j
    let one (v : Fin (n+1)) : Fin 1 ↪ Fin (n+1) := ⟨fun _ => v,fun _ _ _ => Subsingleton.elim _ _⟩
    let q (r : Fin (n+1)) : Fin 5 ↪ Fin (5*(n+1)) :=
      ⟨fun s => finProdFinEquiv (s,r),fun _ _ eq => congrArg Prod.fst (finProdFinEquiv.injective eq)⟩
    let K (r) := L.restrict (one (a r)) (one (b r)) (one r) (q r) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    let key (r : Fin (n+1)) : LinkerIndex 1 → LinkerIndex (n+1)
      | .inl (.inl _) => .inl (.inl (a r))
      | .inl (.inr _) => .inl (.inr (b r))
      | .inr (.inl _) => .inr (.inl r)
      | .inr (.inr s) => .inr (.inr (q r s))
    have part r w : (K r).part w = L.part (key r w) := by rcases w with (_ | _) | (_ | _) <;> rfl
    have distinct {r s} {u v : LinkerIndex 1} (eq : key r u = key s v) : r = s := by
      rcases u with (_ | _) | (_ | u) <;> rcases v with (_ | _) | (_ | v) <;> simp [key] at eq
      all_goals first | exact eq | exact congrArg Prod.snd (finProdFinEquiv.injective eq)
    have onto (z : LinkerIndex (n+1)) : ∃ r w, key r w = z := by
      rcases z with (z | z) | (z | z)
      · exact ⟨a.symm z,.inl (.inl 0),by simp [key]⟩
      · exact ⟨b.symm z,.inl (.inr 0),by simp [key]⟩
      · exact ⟨z,.inr (.inl 0),rfl⟩
      · let p := finProdFinEquiv.symm z
        exact ⟨p.2,.inr (.inr p.1),congrArg (fun w => Sum.inr (Sum.inr w)) (finProdFinEquiv.apply_symm_apply z)⟩
    have total z : z ∈ L.vertices ↔ ∃ r, z ∈ (K r).vertices := by
      constructor
      · intro hz
        obtain ⟨m,_,hm⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨r,w,rfl⟩ := onto m
        exact ⟨r,Finset.mem_biUnion.mpr ⟨w,Finset.mem_univ _,(part r w).symm ▸ hm⟩⟩
      · rintro ⟨r,hr⟩
        obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hr
        exact Finset.mem_biUnion.mpr ⟨key r w,Finset.mem_univ _,part r w ▸ hw⟩
    have separate r s (ne : r ≠ s) {z} (mem : z ∈ (K r).vertices) (mem' : z ∈ (K s).vertices) : False := by
      obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp mem
      obtain ⟨v,_,hv⟩ := Finset.mem_biUnion.mp mem'
      exact Finset.disjoint_left.mp (L.disjoint _ _ (fun he => ne (distinct he))) (part r u ▸ hu) (part s v ▸ hv)
    have pickA (r) : ∃ v, v ∈ (L.indom (a r)).a := by
      have h := (L.indom (a r)).lengths.1
      exact ⟨_,List.getElem_mem (n := 0) (l := (L.indom (a r)).a) (by omega)⟩
    choose entry ha using pickA
    have pickC (r) : ∃ v p, p ∈ (L.connector r).five ∧ p.getLast? = some v := by
      let C := L.connector r
      have h := C.sizeFive
      let p := C.five[0]'(by omega)
      have hp : p ∈ C.five := List.getElem_mem ..
      obtain ⟨_,_,v,_,_,last,_⟩ := C.terminals p hp
      exact ⟨v,p,hp,last⟩
    choose exit sink hs hlast using pickC
    let start r := if r = 0 then x else entry r
    let finish r := if r = top then y else exit r
    have starts (r) : start r ∈ ((K r).indom 0).vertices := by
      change start r ∈ (L.indom (a r)).vertices
      by_cases h : r = 0
      · subst r; simpa [start,a] using hx
      · rw [show start r = entry r by simp [start,h]]
        exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (ha r))))
    have ends (r) : finish r ∈ ((K r).outdom 0).vertices ∨
        ∃ p ∈ ((K r).connector 0).five, p.getLast? = some (finish r) := by
      by_cases h : r = top
      · subst r; left; change finish top ∈ (L.outdom (b top)).vertices
        simpa [finish,b] using hy
      · exact Or.inr ⟨sink r,hs r,by simpa [finish,h] using hlast r⟩
    choose P nd ch head last covers using fun r => oneLinkerHamiltonicity (K r) (starts r) (ends r)
    let order := List.finRange (n+1)
    have beginAt : order.head? = some 0 := by simp [order,List.finRange_succ]
    have endAt : order.getLast? = some top := by
      rw [List.getLast?_eq_getElem?,show order.length = n+1 from List.length_finRange,List.getElem?_eq_getElem (by simp [order])]
      simp [order,top,Fin.last]
    have adj : order.IsChain (fun (r s : Fin (n+1)) => r.val+1 = s.val) := by
      apply List.isChain_iff_getElem.mpr
      simp [order]
    have glue r s (h : r.val+1=s.val) : ∀ u ∈ (P r).getLast?, ∀ v ∈ (P s).head?, T u v := by
      intro u hu v hv
      have rt : r ≠ top := by rintro rfl; change n+1 = s.val at h; omega
      have s₀ : s ≠ 0 := by rintro rfl; change r.val+1 = 0 at h; omega
      rw [last] at hu
      rw [head] at hv
      have eu : exit r = u := by simpa [finish,rt] using hu
      have ev : entry s = v := by simpa [start,s₀] using hv
      subst u v
      exact L.fromSink (a s) r (sink r) (hs r) _ (by simp [hlast]) _ (ha s)
    obtain ⟨l,nd',ch',h₁,h₂,hm⟩ := joinInOrder P order 0 top beginAt endAt (List.nodup_finRange _)
      (fun _ => List.mem_finRange _) adj nd ch (fun r eq => by have := head r; simp [eq] at this)
      (fun r s ne z hr hs => separate r s ne ((covers r z).1 hr) ((covers s z).1 hs)) glue
    exact ⟨l,nd',ch',by simpa [head,start] using h₁,by simpa [last,finish] using h₂,
      fun z => (hm z).trans ((exists_congr (fun r => covers r z)).trans (total z).symm)⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T] {X : Finset V} {t : ℕ}

theorem Linker.indom_subset (L : Linker T t X) (i : Fin t) : (L.indom i).vertices ⊆ L.vertices :=
  Finset.subset_biUnion_of_mem L.part (Finset.mem_univ (α := LinkerIndex t) (.inl (.inl i)))

theorem Linker.outdom_subset (L : Linker T t X) (i : Fin t) : (L.outdom i).vertices ⊆ L.vertices :=
  Finset.subset_biUnion_of_mem L.part (Finset.mem_univ (α := LinkerIndex t) (.inl (.inr i)))

/-- The base rerouting case: the linker joins two outside vertices using exactly
its own vertices internally, so every disjoint external path can stay in place. -/
theorem joinCovered (L : Linker T t X) (i j : Fin t) {x y : V}
    (hne : x ≠ y) (hx : x ∉ L.vertices) (hy : y ∉ L.vertices)
    (hxX : x ∉ X) (hyX : y ∉ X)
    (hxE : x ∉ (L.indom i).uncovered) (hyE : y ∉ (L.outdom j).uncovered) :
    ∃ p : List V, p.Nodup ∧ p.IsChain T ∧ p.head? = some x ∧ p.getLast? = some y ∧
      ∀ z, z ∈ p ↔ z = x ∨ z = y ∨ z ∈ L.vertices := by
  let A := L.indom i
  let B := L.outdom j
  obtain ⟨u,hu,e₁⟩ := A.covers x (by rwa [(L.inException i).1]) hxE
    (fun h => hx (L.indom_subset i (List.mem_toFinset.mpr h)))
  obtain ⟨v,hv,e₂⟩ := B.covers y (by rwa [(L.outException j).1]) hyE
    (fun h => hy (L.outdom_subset j (List.mem_toFinset.mpr h)))
  have inA : u ∈ A.vertices := by
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  have inB : v ∈ B.vertices := by
    apply List.mem_toFinset.mpr
    rcases List.mem_append.mp hv with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  obtain ⟨p,nd,ch,head,last,hm⟩ := linkerHamiltonicity L i j inA inB
  have xn : x ∉ p := fun h => hx ((hm _).1 h)
  have yn : y ∉ x :: p := fun h => (List.mem_cons.mp h).elim (Ne.symm hne) (fun h => hy ((hm y).1 h))
  have ch' : (x :: p).IsChain T := List.isChain_cons.mpr ⟨by simpa [head] using e₁,ch⟩
  have pn : p ≠ [] := fun h => by simp [h] at head
  refine ⟨(x :: p) ++ [y],List.nodup_append.mpr ⟨List.nodup_cons.mpr ⟨xn,nd⟩,by simp,
    fun a ha b hb eq => yn ((eq.trans (List.mem_singleton.mp hb)) ▸ ha)⟩,
    ch'.append (by simp) (by rw [List.getLast?_cons_of_ne_nil pn,last]; simpa using e₂),
    rfl,List.getLast?_concat,?_⟩
  intro z
  simp [hm,or_comm]

/-- The vertices where deleting arcs may destroy domination can be added to the
common exception at a cost of at most one missing-neighbor bound per middle vertex. -/
theorem lostDomination {R : V → V → Prop} (hRT : ∀ x y, R x y → T x y)
    (ht : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) {d : ℕ}
    (holes : ∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (hl : ∀ x, ¬T x x) {m M p : ℕ} (D : Dominator T m M p) :
    ∃ Z : Finset V, Z.card ≤ 2*m*d ∧
      ∀ v, v ∉ D.exceptional → v ∉ D.uncovered → v ∉ D.vertices → v ∉ Z →
        ∃ w ∈ D.b ++ D.c, R v w := by
  choose bad bound rest using holes
  let mid := (D.b ++ D.c).toFinset
  refine ⟨mid.biUnion bad,?_,?_⟩
  · have le := Finset.card_biUnion_le_card_mul mid bad d (fun i _ => bound i)
    have hlen : mid.card ≤ 2*m := by
      have len := List.toFinset_card_le (D.b ++ D.c)
      rw [List.length_append,D.lengths.2.1,D.lengths.2.2.1] at len
      change (D.b ++ D.c).toFinset.card ≤ _
      omega
    exact le.trans (Nat.mul_le_mul_right d hlen)
  · intro v he hu hv hZ
    obtain ⟨w,hw,edge⟩ := D.covers v he hu (fun h => hv (List.mem_toFinset.mpr h))
    have ne : v ≠ w := fun eq => hl w (eq ▸ edge)
    have hn : v ∉ bad w := fun h => hZ (Finset.mem_biUnion.mpr ⟨w,List.mem_toFinset.mpr hw,h⟩)
    exact ⟨w,hw,(rest w v ne hn).resolve_left (fun e => ((ht v w ne).1 edge) (hRT _ _ e))⟩

end Thomassen.Linkers


namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop} [DecidableRel T] {X : Finset V} {t : ℕ}

/-- All internal arcs of a through path. -/
def PathStep (p : List V) (x y : V) : Prop :=
  ∃ (k : ℕ) (hk : k+1 < p.length), p[k] = x ∧ p[k+1] = y

omit [Fintype V] [DecidableEq V] in
theorem PathStep.mem {p : List V} {x y} (h : PathStep p x y) : x ∈ p ∧ y ∈ p := by
  obtain ⟨k,hk,rfl,rfl⟩ := h
  exact ⟨List.getElem_mem ..,List.getElem_mem ..⟩

def Linker.essential (L : Linker T t X) : Finset V :=
  Finset.univ.biUnion fun i => (L.indom i).vertices ∪ (L.outdom i).vertices ∪ (L.connector i).vertices

def Linker.ports (L : Linker T t X) : Finset V :=
  L.essential ∪ Finset.univ.biUnion fun j => (L.path j).head?.toFinset ∪ (L.path j).getLast?.toFinset

/-- Reserve arcs between ports and arcs along the through paths. -/
def Linker.owned (L : Linker T t X) (x y : V) : Prop :=
  T x y ∧ ((x ∈ L.ports ∧ y ∈ L.ports) ∨ ∃ j, PathStep (L.path j) x y)

theorem Linker.ports_card (L : Linker T t X) : L.ports.card ≤ 114*t := by
  have es (i : Fin t) : ((L.indom i).vertices ∪ (L.outdom i).vertices ∪ (L.connector i).vertices).card ≤ 104 := by
    have h := Finset.card_union_le (L.indom i).vertices (L.outdom i).vertices
    have h' := Finset.card_union_le ((L.indom i).vertices ∪ (L.outdom i).vertices) (L.connector i).vertices
    have c : (L.connector i).vertices.card ≤ 40 := (List.toFinset_card_le _).trans (L.connector i).size
    rw [(L.indom i).vertexCount,(L.outdom i).vertexCount] at h
    omega
  have small := Finset.card_biUnion_le_card_mul Finset.univ _ 104 (fun i _ => es i)
  change L.essential.card ≤ Finset.univ.card*104 at small
  have opt (o : Option V) : o.toFinset.card ≤ 1 := by cases o <;> simp
  have ends (j : Fin (5*t)) : ((L.path j).head?.toFinset ∪ (L.path j).getLast?.toFinset).card ≤ 2 :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (opt _) (opt _))
  have h := Finset.card_biUnion_le_card_mul Finset.univ _ 2 (fun j _ => ends j)
  have bound := Finset.card_union_le L.essential (Finset.univ.biUnion fun j =>
    (L.path j).head?.toFinset ∪ (L.path j).getLast?.toFinset)
  simp only [Finset.card_univ,Fintype.card_fin] at small h
  unfold Linker.ports
  omega

private theorem path_distinct (L : Linker T t X) {i j} {z} (hi : z ∈ L.path i) (hj : z ∈ L.path j) : i = j := by
  by_contra ne
  apply Finset.disjoint_left.mp (L.disjoint (.inr (.inr i)) (.inr (.inr j)) (by simpa using ne))
    (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)

theorem Linker.owned_degree (L : Linker T t X) (v : V) :
    ∃ S : Finset V, S.card ≤ 114*t+2 ∧ ∀ w, L.owned v w ∨ L.owned w v → w ∈ S := by
  classical
  let O := Finset.univ.filter fun w => ∃ j, PathStep (L.path j) v w
  let I := Finset.univ.filter fun w => ∃ j, PathStep (L.path j) w v
  have ho : O.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hy).2
    obtain rfl := path_distinct L ha.mem.1 hb.mem.1
    obtain ⟨u,hu,h₁,rfl⟩ := ha
    obtain ⟨w,hw,h₂,rfl⟩ := hb
    obtain rfl := (L.through a).2.1.getElem_inj_iff.mp (h₁.trans h₂.symm)
    rfl
  have hi : I.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,ha⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨b,hb⟩ := (Finset.mem_filter.mp hy).2
    obtain rfl := path_distinct L ha.mem.2 hb.mem.2
    obtain ⟨u,hu,rfl,h₁⟩ := ha
    obtain ⟨w,hw,rfl,h₂⟩ := hb
    obtain rfl := Nat.succ.inj ((L.through a).2.1.getElem_inj_iff.mp (h₁.trans h₂.symm))
    rfl
  refine ⟨L.ports ∪ O ∪ I,?_,?_⟩
  · have := Finset.card_union_le L.ports O
    have := Finset.card_union_le (L.ports ∪ O) I
    have := L.ports_card
    omega
  · intro w h
    rcases h with ⟨_,⟨_,hp⟩ | h⟩ | ⟨_,⟨hp,_⟩ | h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem Linker.ports_subset (L : Linker T t X) : L.ports ⊆ L.vertices := by
  intro z hz
  rcases Finset.mem_union.mp hz with h | h
  · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    rcases Finset.mem_union.mp hi with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact L.indom_subset i h
      · exact L.outdom_subset i h
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inl i),Finset.mem_univ _,h⟩
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
    refine Finset.mem_biUnion.mpr ⟨.inr (.inr j),Finset.mem_univ _,List.mem_toFinset.mpr ?_⟩
    exact (Finset.mem_union.mp hj).elim (fun h => List.mem_of_mem_head? (Option.mem_toFinset.mp h))
      (fun h => List.mem_of_mem_getLast? (Option.mem_toFinset.mp h))

theorem Linker.owned_vertices (L : Linker T t X) {x y : V} (h : L.owned x y) : x ∈ L.vertices ∧ y ∈ L.vertices := by
  rcases h.2 with ⟨hx,hy⟩ | ⟨j,e⟩
  · exact ⟨L.ports_subset hx,L.ports_subset hy⟩
  · have sub {v} (h : v ∈ L.path j) : v ∈ L.vertices :=
      Finset.mem_biUnion.mpr ⟨.inr (.inr j),Finset.mem_univ _,List.mem_toFinset.mpr h⟩
    exact ⟨sub e.mem.1,sub e.mem.2⟩

end Thomassen.Linkers


namespace OMA.R_opg_edge_disjoint_hamilton_cycles_R1

open OMA.S_opg_edge_disjoint_hamilton_cycles

/-- Reserve a private family of linker arcs for each round. In a dense remainder of the common
arcs, a linking family occupies S. Given a path partition outside S, one can close
a spanning cycle or consume a linker to obtain a partition with one fewer path slot.
Empty path slots are allowed. The family predicate may depend on the remainder. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ d f : ℕ,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (T : V → V → Prop),
  (∀ v, ¬ T v v) → (∀ u v, u ≠ v → (T u v ↔ ¬ T v u)) →
  IsStronglyConnectedOfOrder T f →
  ∃ (B : V → V → Prop) (E : Fin k → V → V → Prop),
    (∀ x y, B x y → T x y) ∧
    (∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → B v w ∨ B w v) ∧
    (∀ i x y, E i x y → T x y ∧ ¬ B x y) ∧
    (∀ i j, i ≠ j → ∀ x y, E i x y → ¬ E j x y) ∧
    ∀ i (D : V → V → Prop), (∀ x y, D x y → B x y) →
      (∀ v, ∃ S : Finset V, S.card ≤ d + 2*k ∧ ∀ w, w ≠ v → w ∉ S → D v w ∨ D w v) →
      let R := fun x y => D x y ∨ E i x y
      let covered := fun (m : ℕ) (S : Finset V) =>
        ∃ P : Fin m → List V, (∀ j, (P j).Nodup ∧ (P j).IsChain R) ∧
          (∀ v, (∃ j, v ∈ P j) ↔ v ∉ S) ∧ ∀ j l, j ≠ l → ∀ v, v ∈ P j → v ∉ P l
      ∃ (L : ℕ → Finset V → Prop) (A : Finset V), L (d + 2*k + 1) A ∧
        ∀ m S, L (m+1) S → covered (m+1) S →
          (∃ p : List V, p.Nodup ∧ (∀ x, x ∈ p) ∧ (p ++ p.take 1).IsChain R) ∨
          (0 < m ∧ ∃ S', L m S' ∧ covered m S')

/-- Greedy coloring of the pairs missing both directions. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop) (r : ℕ),
  (∀ v, ∃ S : Finset V, S.card ≤ r ∧ ∀ w, w ≠ v → w ∉ S → D v w ∨ D w v) →
  ∃ c : V → Fin (r+1), ∀ v w, v ≠ w → c v = c w → D v w ∨ D w v

/-- Rédei's path theorem on an arbitrary semicomplete set of vertices. -/
def H3 : Prop := ∀ (V : Type) [DecidableEq V] (D : V → V → Prop) (S : Finset V),
  (∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y ∨ D y x) →
  ∃ p : List V, p.Nodup ∧ p.toFinset = S ∧ p.IsChain D

theorem enumerateCycle {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (p : List V) (hn : p.Nodup) (hm : ∀ x, x ∈ p) (hc : (p ++ p.take 1).IsChain R) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, R (e i) (e (finRotate _ i)) := by
  have step (i : Fin p.length) : R (p.get i) (p.get (finRotate _ i)) := by
    cases p with
    | nil => exact Fin.elim0 i
    | cons a t =>
      obtain ⟨j, hj⟩ := i
      change j < t.length + 1 at hj
      change ((a :: t) ++ [a]).IsChain R at hc
      have h := List.isChain_iff_getElem.mp hc j (by simp; omega)
      rw [List.getElem_append_left (by simpa using hj)] at h
      by_cases hlt : j < t.length
      · rw [List.getElem_append_left (by simp; omega)] at h
        change R _ ((a :: t).get (finRotate (t.length + 1) ⟨j, hj⟩))
        rw [finRotate_of_lt hlt]
        exact h
      · have heq : j = t.length := by omega
        subst j
        rw [List.getElem_append_right (by simp)] at h
        change R _ ((a :: t).get (finRotate (t.length + 1) ⟨t.length, hj⟩))
        rw [finRotate_last']
        simpa using h
  let e := hn.getEquivOfForallMemList p hm
  have liftEnum (n : ℕ) (h : n = p.length) :
      ∃ f : Fin n ≃ V, ∀ i, R (f i) (f (finRotate _ i)) := by
    subst n
    exact ⟨e, step⟩
  exact liftEnum _ (by simpa using (Fintype.card_congr e).symm)

theorem cover (color : H2) (path : H3) {V : Type} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) (r : ℕ) (A : Finset V)
    (h : ∀ v, ∃ S : Finset V, S.card ≤ r ∧ ∀ w, w ≠ v → w ∉ S → D v w ∨ D w v) :
    ∃ P : Fin (r+1) → List V, (∀ j, (P j).Nodup ∧ (P j).IsChain D) ∧
      (∀ v, (∃ j, v ∈ P j) ↔ v ∉ A) ∧
      ∀ j l, j ≠ l → ∀ v, v ∈ P j → v ∉ P l := by
  classical
  obtain ⟨c, hc⟩ := color V D r h
  let F (j : Fin (r+1)) := Finset.univ.filter fun v => v ∉ A ∧ c v = j
  have hF (j) : ∀ x ∈ F j, ∀ y ∈ F j, x ≠ y → D x y ∨ D y x := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun x hx y hy hxy => hc x y hxy (hx.2.trans hy.2.symm)
  choose P hn hs hp using fun j => path V D (F j) (hF j)
  have hm (v) (j) : v ∈ P j ↔ v ∉ A ∧ c v = j := by
    rw [← List.mem_toFinset, hs]; simp [F]
  refine ⟨P, fun j => ⟨hn j, hp j⟩, ?_, ?_⟩
  · intro v
    simp only [hm]
    exact ⟨fun ⟨_, hv, _⟩ => hv, fun hv => ⟨c v, hv, rfl⟩⟩
  · intro j l hjl v hv hw
    exact hjl (((hm v j).1 hv).2.symm.trans ((hm v l).1 hw).2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_edge_disjoint_hamilton_cycles.main := by
  classical
  intro gadget color path k hk
  obtain ⟨d, f, hf⟩ := gadget k hk
  refine ⟨f, ?_⟩
  intro V _ _ T hloop htor hconn
  obtain ⟨B, E, hBT, hB, hE, hdis, hjoin⟩ := hf V T hloop htor hconn
  let arc (e : Fin (Fintype.card V) ≃ V) (x y : V) := e (finRotate _ (e.symm x)) = y
  have pack (n : ℕ) (hn : n ≤ k) :
      ∃ (H : Fin n → (Fin (Fintype.card V) ≃ V)) (D : V → V → Prop),
        (∀ x y, D x y → B x y) ∧
        (∀ v, ∃ S : Finset V, S.card ≤ d + 2*n ∧ ∀ w, w ≠ v → w ∉ S → D v w ∨ D w v) ∧
        (∀ i m, T (H i m) (H i (finRotate _ m))) ∧
        (∀ i j, i ≠ j → ∀ x y, arc (H i) x y → ¬ arc (H j) x y) ∧
        (∀ i x y, arc (H i) x y → ¬ D x y) ∧
        (∀ i (j : Fin k), n ≤ j.val → ∀ x y, arc (H i) x y → ¬ E j x y) := by
    induction n with
    | zero =>
      exact ⟨Fin.elim0, B, fun _ _ => id, by simpa using hB,
        fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
    | succ n ih =>
      obtain ⟨H, D, hDB, hD, hT, hd, hfree, hfuture⟩ := ih (by omega)
      let i : Fin k := ⟨n, by omega⟩
      have bound (v) : ∃ S : Finset V, S.card ≤ d + 2*k ∧
          ∀ w, w ≠ v → w ∉ S → D v w ∨ D w v := by
        obtain ⟨S, hS, hw⟩ := hD v
        exact ⟨S, by omega, hw⟩
      let R x y := D x y ∨ E i x y
      obtain ⟨L, A, hL, merge⟩ := hjoin i D hDB bound
      have boundR (v) : ∃ S : Finset V, S.card ≤ d + 2*k ∧
          ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v := by
        obtain ⟨S, hS, hw⟩ := bound v
        exact ⟨S, hS, fun w hwv hwS => (hw w hwv hwS).imp Or.inl Or.inl⟩
      have close (t : ℕ) (A' : Finset V) (hL' : L (t+1) A')
          (hc : ∃ P : Fin (t+1) → List V, (∀ j, (P j).Nodup ∧ (P j).IsChain R) ∧
            (∀ v, (∃ j, v ∈ P j) ↔ v ∉ A') ∧ ∀ j l, j ≠ l → ∀ v, v ∈ P j → v ∉ P l) :
          ∃ e : Fin (Fintype.card V) ≃ V, ∀ j, R (e j) (e (finRotate _ j)) := by
        induction t generalizing A' with
        | zero =>
          rcases merge 0 A' hL' hc with ⟨p, hn', hm, hp⟩ | ⟨hlt, _⟩
          · exact enumerateCycle R p hn' hm hp
          · omega
        | succ t ih' =>
          rcases merge (t+1) A' hL' hc with ⟨p, hn', hm, hp⟩ | ⟨_, S, hs, hcov⟩
          · exact enumerateCycle R p hn' hm hp
          · exact ih' S hs hcov
      obtain ⟨e, he⟩ := close _ A hL (cover color path R _ A boundR)
      have he' (x y) (h : arc e x y) : D x y ∨ E i x y := by
        simpa only [R, Equiv.apply_symm_apply, show e (finRotate _ (e.symm x)) = y from h] using he (e.symm x)
      let D' x y := D x y ∧ ¬ arc e x y
      refine ⟨Fin.snoc H e, D', fun x y h => hDB x y h.1, ?_, ?_, ?_, ?_, ?_⟩
      · intro v
        obtain ⟨S, hS, hw⟩ := hD v
        let a := e (finRotate _ (e.symm v))
        let b := e ((finRotate _).symm (e.symm v))
        refine ⟨insert a (insert b S), ?_, ?_⟩
        · have h₁ := Finset.card_insert_le a (insert b S)
          have h₂ := Finset.card_insert_le b S
          omega
        · intro w hne hnot
          simp only [Finset.mem_insert, not_or] at hnot
          rcases hw w hne hnot.2.2 with h | h
          · exact Or.inl ⟨h, fun ha => hnot.1 ha.symm⟩
          · refine Or.inr ⟨h, fun ha => hnot.2.1 ?_⟩
            change e (finRotate _ (e.symm w)) = v at ha
            simpa only [b, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using congrArg (fun z => e ((finRotate _).symm (e.symm z))) ha
      · refine Fin.lastCases ?_ (fun j => ?_)
        · simpa using fun m => (he m).elim (fun h => hBT _ _ (hDB _ _ h)) (fun h => (hE _ _ _ h).1)
        · simpa using hT j
      · have sep (j) (x y) (h : arc (H j) x y) : ¬ arc e x y := fun hn' =>
          (he' x y hn').elim (hfree j x y h) (hfuture j i (by rfl) x y h)
        intro j l
        refine Fin.lastCases ?_ (fun j' => ?_) j <;> refine Fin.lastCases ?_ (fun l' => ?_) l
        · simp
        · simpa using fun (_ : Fin.last n ≠ l'.castSucc) x y h₁ h₂ => sep l' x y h₂ h₁
        · simpa using fun (_ : j'.castSucc ≠ Fin.last n) => sep j'
        · simpa using hd j' l'
      · refine Fin.lastCases ?_ (fun j => ?_)
        · simpa using fun x y (h : arc e x y) (hh : D' x y) => hh.2 h
        · simpa using fun x y (h : arc (H j) x y) (hh : D' x y) => hfree j x y h hh.1
      · refine Fin.lastCases ?_ (fun j => ?_)
        · simp only [Fin.snoc_last]
          intro l hl x y h he₁
          rcases he' x y h with hd' | he₂
          · exact (hE _ _ _ he₁).2 (hDB _ _ hd')
          · exact hdis i l (by intro eq; have := congrArg Fin.val eq; dsimp [i] at this; omega)
              x y he₂ he₁
        · simpa using fun l (hl : n+1 ≤ Fin.val l) => hfuture j l (by omega)
  obtain ⟨H, _, _, _, hT, hd, _, _⟩ := pack k le_rfl
  refine ⟨H, hT, ?_⟩
  intro i j hij m m' eqs
  apply hd i j hij (H i m) (H i (finRotate _ m))
  · exact congrArg (fun t => H i (finRotate _ t)) ((H i).symm_apply_apply m)
  · rw [eqs.1, eqs.2]
    exact congrArg (fun t => H j (finRotate _ t)) ((H j).symm_apply_apply m')

end OMA.R_opg_edge_disjoint_hamilton_cycles_R1


namespace Thomassen.Linkers

open OMA.S_opg_edge_disjoint_hamilton_cycles
open OMA.R_opg_edge_disjoint_hamilton_cycles_R1

/-- Remaining spanning rerouting statement. The initial cover may contain empty
path slots. The parameter s allows the degree margin to depend on the number
of missing neighbors and on the size of the common exceptional set. -/
def SpanningRerouting : Prop := ∀ r M : ℕ, ∃ s : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    (T : V → V → Prop) [DecidableRel T] (_ : ∀ v, ¬ T v v)
    (_ : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (_ : ∀ v, s ≤ (Finset.univ.filter (T v)).card ∧ s ≤ (Finset.univ.filter (fun w => T w v)).card)
    (X : Finset V) (_ : X.card ≤ M) (L : Fin (r+1) → Linker T 16 X)
    (_ : ∀ i j, i ≠ j → Disjoint (L i).vertices (L j).vertices)
    (_ : r+2 ≤ (Finset.univ \ Finset.univ.biUnion (fun i => (L i).vertices)).card)
    (R : V → V → Prop) (_ : ∀ x y, R x y → T x y)
    (_ : ∀ v, ∃ S : Finset V, S.card ≤ r ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (_ : ∀ i x y, (L i).owned x y → R x y) (P : Fin (r+1) → List V)
    (_ : ∀ j, (P j).Nodup ∧ (P j).IsChain R)
    (_ : ∀ v, (∃ j, v ∈ P j) ↔ ∀ i, v ∉ (L i).vertices)
    (_ : ∀ j l, j ≠ l → ∀ v, v ∈ P j → v ∉ P l),
    ∃ p : List V, p.Nodup ∧ (∀ v, v ∈ p) ∧ (p ++ p.take 1).IsChain R

private theorem reserveFamily {V I : Type} [DecidableEq V] {T : V → V → Prop}
    (hl : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) (S : I → Finset V) (E : I → V → V → Prop)
    (dis : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (support : ∀ i x y, E i x y → x ∈ S i ∧ y ∈ S i)
    (d : ℕ) (bound : ∀ i v, ∃ F : Finset V, F.card ≤ d ∧ ∀ w, E i v w ∨ E i w v → w ∈ F) :
    (∀ v, ∃ F : Finset V, F.card ≤ d ∧ ∀ w, w ≠ v → w ∉ F →
      (T v w ∧ ¬∃ i, E i v w) ∨ (T w v ∧ ¬∃ i, E i w v)) ∧
    (∀ i j x y, E i x y → E j x y → i = j) := by
  classical
  have same {i j v} (hi : v ∈ S i) (hj : v ∈ S j) : i = j := by
    by_contra ne
    exact Finset.disjoint_left.mp (dis i j ne) hi hj
  refine ⟨fun v => ?_,fun i j x y h h' => same (support i x y h).1 (support j x y h').1⟩
  have avoid : ∃ F : Finset V, F.card ≤ d ∧ ∀ i w, E i v w ∨ E i w v → w ∈ F := by
    by_cases hv : ∃ i, v ∈ S i
    · obtain ⟨i,hi⟩ := hv
      obtain ⟨F,hF,good⟩ := bound i v
      refine ⟨F,hF,fun j w h => ?_⟩
      have eq := same hi (h.elim (fun e => (support j _ _ e).1) (fun e => (support j _ _ e).2))
      exact good w (eq.symm ▸ h)
    · exact ⟨∅,by simp,fun j w h => False.elim (hv ⟨j,h.elim (fun e => (support j _ _ e).1)
        (fun e => (support j _ _ e).2)⟩)⟩
  obtain ⟨F,hF,avoid⟩ := avoid
  refine ⟨F,hF,fun w ne hw => ?_⟩
  by_cases e : T v w
  · exact Or.inl ⟨e,fun ⟨i,h⟩ => hw (avoid i w (Or.inl h))⟩
  · exact Or.inr ⟨(hl w v ne).2 e,fun ⟨i,h⟩ => hw (avoid i w (Or.inr h))⟩

private theorem outsideGroup {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} (hk : 2 ≤ k)
    (G : Fin (k*(r+1)) → Finset V) (size : ∀ j, 2 ≤ (G j).card)
    (dis : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (i : Fin k) :
    r+2 ≤ (Finset.univ \ Finset.univ.biUnion (fun j : Fin (r+1) => G (finProdFinEquiv (i,j)))).card := by
  let other : Fin k := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have diff : i ≠ other := by intro eq; have h := congrArg Fin.val eq; dsimp only [other] at h; split at h <;> simp_all
  let S (a : Fin k) (b : Fin (r+1)) := G (finProdFinEquiv (a,b))
  have separate {a c : Fin k} {b d : Fin (r+1)} (ne : (a,b) ≠ (c,d)) :
      Disjoint (S a b) (S c d) := dis _ _ (finProdFinEquiv.injective.ne ne)
  have pair : (↑(Finset.univ : Finset (Fin (r+1))) : Set _).PairwiseDisjoint (S other) :=
    fun a _ b _ ne => separate (fun h => ne (congrArg Prod.snd h))
  have small (j : Fin (r+1)) : 2 ≤ (S other j).card := size _
  have sub : Finset.univ.biUnion (S other) ⊆ Finset.univ \ Finset.univ.biUnion (S i) := by
    intro z hz
    obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun h => ?_⟩
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp h
    exact Finset.disjoint_left.mp (separate (a := i) (b := a) (c := other) (d := b)
      (fun h => diff (congrArg Prod.fst h))) ha hb
  have bound := Finset.card_le_card sub
  rw [Finset.card_biUnion pair] at bound
  have big := (Finset.sum_le_sum (s := Finset.univ) (fun j _ => small j)).trans bound
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at big
  exact (by omega : r+2 ≤ (r+1)*2).trans big

/-- All construction, arc reservation and degree accounting needed by R1.H1. -/
theorem H1_of_spanningRerouting (route : SpanningRerouting) : H1 := by
  classical
  intro k hk
  obtain ⟨d,hd⟩ : ∃ d : ℕ, d = 114*16+2 := ⟨_,rfl⟩
  let r := d+2*k
  obtain ⟨f,M,existsFamily⟩ := linkerExistence (k*(r+1)) 16
  obtain ⟨s,close⟩ := route r M
  refine ⟨d,max f s,?_⟩
  intro V _ _ T hl ht hc
  let _ : DecidableRel T := Classical.decRel _
  have hc' : IsStronglyConnectedOfOrder T f := ⟨(le_max_left f s).trans_lt hc.1,
    fun S h => hc.2 S (h.trans_le (le_max_left f s))⟩
  obtain ⟨X,L,hX,dis⟩ := existsFamily T hl ht hc'
  let idx (i : Fin k) (j : Fin (r+1)) := finProdFinEquiv (i,j)
  let B x y := T x y ∧ ¬∃ a, (L a).owned x y
  let E (i : Fin k) x y := ∃ j, (L (idx i j)).owned x y
  obtain ⟨base,nonoverlap⟩ := reserveFamily ht (fun a => (L a).vertices) (fun a => (L a).owned)
    dis (fun a _ _ h => (L a).owned_vertices h) d (fun a v => by rw [hd]; exact (L a).owned_degree v)
  refine ⟨B,E,fun _ _ h => h.1,base,?_,?_,?_⟩
  · rintro i x y ⟨j,h⟩
    exact ⟨h.1,fun hb => hb.2 ⟨_,h⟩⟩
  · rintro i j ne x y ⟨a,h⟩ ⟨b,h'⟩
    exact ne (congrArg Prod.fst (finProdFinEquiv.injective (nonoverlap (idx i a) (idx j b) x y h h')))
  · intro i D hD holes
    let R x y := D x y ∨ E i x y
    let L' (j) := L (idx i j)
    let A := Finset.univ.biUnion fun j => (L' j).vertices
    refine ⟨fun m S => m = r+1 ∧ S = A,A,⟨rfl,rfl⟩,?_⟩
    rintro m S ⟨eq,rfl⟩ covered
    have mr : m = r := Nat.succ.inj eq
    subst m
    obtain ⟨P,paths,mem,pdis⟩ := covered
    left
    apply close T hl ht (fun v => by
      obtain ⟨out,inn⟩ := minimumSemidegree hc hl v
      exact ⟨(le_max_right f s).trans out,(le_max_right f s).trans inn⟩) X hX L'
    · intro a b ne
      exact dis _ _ (fun h => ne (congrArg Prod.snd (finProdFinEquiv.injective h)))
    · apply outsideGroup hk (fun j => (L j).vertices) _ dis i
      intro j
      have h := Finset.card_le_card ((L j).indom_subset 0)
      rw [((L j).indom 0).vertexCount] at h
      exact (by decide : 2 ≤ 8+8+8+8).trans h
    · exact fun x y h => h.elim (fun hd => (hD _ _ hd).1) (fun ⟨_,h'⟩ => h'.1)
    · intro v
      obtain ⟨S,hs,h⟩ := holes v
      exact ⟨S,hs,fun w ne hw => (h w ne hw).imp Or.inl Or.inl⟩
    · exact fun j x y h => Or.inr ⟨j,h⟩
    · exact paths
    · intro z
      simpa [A] using mem z
    · exact pdis

end Thomassen.Linkers


namespace ThomassenColoring

private theorem greedy {V : Type} [DecidableEq V] {D : V → V → Prop} {r : ℕ}
    (h : ∀ v, ∃ S : Finset V, S.card ≤ r ∧ ∀ w, w ≠ v → w ∉ S → D v w ∨ D w v)
    (A : Finset V) : ∃ c : V → Fin (r+1),
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → c x = c y → D x y ∨ D y x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert v A hv ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨S, hs, hw⟩ := h v
    have hlt : (S.image c).card < Fintype.card (Fin (r+1)) := by
      have := Finset.card_image_le (s := S) (f := c)
      simp only [Fintype.card_fin]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    let c' (x : V) := if x = v then z else c x
    have fresh (w) (hne : w ≠ v) (he : c' w = c' v) : D v w ∨ D w v := by
      have he' : c w = z := by simpa [c', hne] using he
      exact hw w hne fun hmem => hz (Finset.mem_image.mpr ⟨w, hmem, he'⟩)
    refine ⟨c', ?_⟩
    intro x hx y hy hxy he
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact fresh y hxy.symm he.symm
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact (fresh x hxy he).symm
    · have hx' : x ≠ v := fun e => hv (e ▸ hx)
      have hy' : y ≠ v := fun e => hv (e ▸ hy)
      exact hc x hx y hy hxy (by simpa [c', hx', hy'] using he)

end ThomassenColoring

private theorem provedColoring : OMA.R_opg_edge_disjoint_hamilton_cycles_R1.H2 := by
  intro V _ _ D r h
  obtain ⟨c, hc⟩ := ThomassenColoring.greedy h (Finset.univ : Finset V)
  exact ⟨c, fun x y => hc x (Finset.mem_univ _) y (Finset.mem_univ _)⟩


namespace ThomassenPath

private def place {V : Type} (D : V → V → Prop) [DecidableRel D] (v : V) : List V → List V
  | [] => [v]
  | w :: ws => if D v w then v :: w :: ws else w :: place D v ws

private theorem place_perm {V : Type} (D : V → V → Prop) [DecidableRel D] (v : V)
    (p : List V) : (place D v p).Perm (v :: p) := by
  induction p with
  | nil => rfl
  | cons w ws ih =>
    simp only [place]
    split
    · rfl
    · exact (ih.cons w).trans (List.Perm.swap _ _ _)

private theorem place_chain {V : Type} (D : V → V → Prop) [DecidableRel D] (v : V)
    (p : List V) (hp : p.IsChain D) (h : ∀ w ∈ p, D v w ∨ D w v) : (place D v p).IsChain D := by
  induction p with
  | nil => simp [place]
  | cons w ws ih =>
    by_cases h₁ : D v w
    · simpa [place, h₁] using List.isChain_cons_cons.mpr (And.intro h₁ hp)
    · have h₂ := (h w (by simp)).resolve_left h₁
      have ht := ih hp.tail (fun z hz => h z (by simp [hz]))
      rw [place, if_neg h₁]
      cases ws with
      | nil => simpa [place] using h₂
      | cons a as =>
        have hwa := (List.isChain_cons_cons.mp hp).1
        by_cases hva : D v a
        · rw [place, if_pos hva] at ht ⊢
          exact List.isChain_cons_cons.mpr ⟨h₂, ht⟩
        · rw [place, if_neg hva] at ht ⊢
          exact List.isChain_cons_cons.mpr ⟨hwa, ht⟩

private theorem path {V : Type} [DecidableEq V] (D : V → V → Prop) (S : Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → D x y ∨ D y x) :
    ∃ p : List V, p.Nodup ∧ p.toFinset = S ∧ p.IsChain D := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert v S hv ih =>
    obtain ⟨p, hn, hs, hp⟩ := ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
    have hm (w) : w ∈ p ↔ w ∈ S := by rw [← hs, List.mem_toFinset]
    have he := place_perm D v p
    refine ⟨place D v p, he.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hh => hv ((hm _).mp hh), hn⟩),
      ?_, place_chain D v p hp ?_⟩
    · ext w
      simp [he.mem_iff, hm]
    · intro w hw
      have hw' := (hm w).mp hw
      exact h v (by simp) w (by simp [hw']) (fun e => hv (e ▸ hw'))

end ThomassenPath

private theorem provedPath : OMA.R_opg_edge_disjoint_hamilton_cycles_R1.H3 := by
  intro V _ D S h
  exact ThomassenPath.path D S h

theorem remaining : _root_.OMA.R_opg_edge_disjoint_hamilton_cycles_R1.H1 → type_of% @_root_.OMA.S_opg_edge_disjoint_hamilton_cycles.main :=
  fun h => _root_.OMA.R_opg_edge_disjoint_hamilton_cycles_R1.main h provedColoring provedPath

theorem Thomassen.conditionalSolution : Thomassen.Linkers.SpanningRerouting → type_of% @_root_.OMA.S_opg_edge_disjoint_hamilton_cycles.main :=
  fun h => remaining (Thomassen.Linkers.H1_of_spanningRerouting h)

namespace Thomassen.Linkers

/-- Among sufficiently many neighbors there is either a free vertex or an internal
vertex whose predecessor and successor both avoid their respective forbidden sets.
The neighbor sets for the predecessor and successor may be different. -/
theorem chooseReroutingVertex {V I : Type} [DecidableEq V] [Fintype I]
    (P : I → List V) (nd : ∀ i, (P i).Nodup)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (N F A B : Finset V)
    (size : F.card + A.card + B.card + 2*Fintype.card I < N.card) :
    ∃ z ∈ N, z ∉ F ∧ ((∀ i, z ∉ P i) ∨
      ∃ (i : I) (k : ℕ) (hk : k+2 < (P i).length), (P i)[k+1] = z ∧
        (P i)[k] ∉ A ∧ (P i)[k+2] ∉ B) := by
  classical
  obtain ⟨default,_⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
  let Pos := (i : I) × Fin (P i).length
  let get (a : Pos) := (P a.1).get a.2
  have inj : Function.Injective get := by
    rintro ⟨i,k⟩ ⟨j,l⟩ h
    by_cases eq : i = j
    · subst j
      exact congrArg (Sigma.mk i) ((nd i).injective_get h)
    · exact (dis _ _ eq _ (List.get_mem ..) (show (P i).get k ∈ P j from by rw [show (P i).get k = (P j).get l from h]; exact List.get_mem ..)).elim
  let step (f : ℕ → ℕ) (z : V) :=
    if h : ∃ a, get a = z then ((P h.choose.1)[f h.choose.2.val]?).getD default else default
  have step_get (f : ℕ → ℕ) (i : I) (k : Fin (P i).length) :
      step f ((P i).get k) = ((P i)[f k.val]?).getD default := by
    change step f (get ⟨i,k⟩) = _
    have ex : ∃ a, get a = get ⟨i,k⟩ := ⟨_,rfl⟩
    dsimp only [step]
    rw [dif_pos ex,inj ex.choose_spec]
  let H := Finset.univ.image fun i => (P i).head?.getD default
  let L := Finset.univ.image fun i => (P i).getLast?.getD default
  let A' := A.image (step (·+1))
  let B' := B.image (step (·-1))
  let bad := F ∪ A' ∪ B' ∪ H ∪ L
  have hbad : bad.card < N.card := by
    have := Finset.card_union_le F A'
    have := Finset.card_union_le (F ∪ A') B'
    have := Finset.card_union_le (F ∪ A' ∪ B') H
    have := Finset.card_union_le (F ∪ A' ∪ B' ∪ H) L
    have a : A'.card ≤ A.card := Finset.card_image_le
    have b : B'.card ≤ B.card := Finset.card_image_le
    have h : H.card ≤ Fintype.card I := (Finset.card_image_le).trans (Finset.card_univ.le)
    have l : L.card ≤ Fintype.card I := (Finset.card_image_le).trans (Finset.card_univ.le)
    dsimp only [bad]
    omega
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad
  simp only [bad,Finset.mem_union,not_or] at hz'
  obtain ⟨⟨⟨⟨zf,za⟩,zb⟩,zh⟩,zl⟩ := hz'
  refine ⟨z,hz,zf,?_⟩
  by_cases occupied : ∃ i, z ∈ P i
  · right
    obtain ⟨i,hi⟩ := occupied
    obtain ⟨k,hk,he⟩ := List.getElem_of_mem hi
    have hk₀ : k ≠ 0 := by
      rintro rfl
      apply zh
      apply Finset.mem_image.mpr
      exact ⟨i,Finset.mem_univ _,by simpa [List.head?_eq_getElem?,List.getElem?_eq_getElem hk] using he⟩
    have hn : k+1 < (P i).length := by
      by_contra! h
      apply zl
      apply Finset.mem_image.mpr
      have eq : (P i).length-1=k := by omega
      exact ⟨i,Finset.mem_univ _,by simpa [List.getLast?_eq_getElem?,eq,List.getElem?_eq_getElem hk] using he⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    refine ⟨i,j,hn,he,?_,?_⟩
    · intro mem
      apply za
      have stepEq := step_get (·+1) i ⟨j,by omega⟩
      exact Finset.mem_image.mpr ⟨_,mem,stepEq.trans (by simpa [List.getElem?_eq_getElem hk] using he)⟩
    · intro mem
      apply zb
      have stepEq := step_get (·-1) i ⟨j+2,hn⟩
      exact Finset.mem_image.mpr ⟨_,mem,stepEq.trans (by simpa [List.getElem?_eq_getElem hk] using he)⟩
  · exact Or.inl (fun i h => occupied ⟨i,h⟩)

end Thomassen.Linkers

namespace Thomassen.Repair

variable {V I : Type} [DecidableEq V]

/-- An internal vertex on an existing path together with its two adjacent vertices. -/
structure Spot (P : I → List V) where
  path : I
  pos : ℕ
  room : pos+2 < (P path).length

namespace Spot
variable {P : I → List V}
def left (s : Spot P) := (P s.path)[s.pos]'(by have := s.room; omega)
def center (s : Spot P) := (P s.path)[s.pos+1]'(by have := s.room; omega)
def right (s : Spot P) := (P s.path)[s.pos+2]'(s.room)
def vertices (s : Spot P) : Finset V := {s.left,s.center,s.right}
theorem card (s : Spot P) : s.vertices.card ≤ 3 := by
  have h := Finset.card_insert_le s.left {s.center,s.right}
  have h' := Finset.card_insert_le s.center {s.right}
  simp only [Finset.card_singleton] at h'
  unfold vertices
  omega
end Spot

/-- A repair plan can steal a neighbor for either end of a new path. An occupied
neighbor creates a second demand between its predecessor and successor. The two
children get disjoint intervals of linker indices, and disjoint sets of selected
vertices. Free neighbors create no second demand. -/
inductive Plan (P : I → List V) (R : V → V → Prop) (entry exit : ℕ → V → Prop) :
    ℕ → ℕ → V → V → Finset V → Prop where
  | direct {i x y} : entry i x → exit i y → Plan P R entry exit i 0 x y ∅
  | skip {i n x y W} : Plan P R entry exit i n x y W → Plan P R entry exit i (n+1) x y W
  | freeLeft {i n x y z W} : R x z → (∀ j, z ∉ P j) → z ∉ W →
      Plan P R entry exit i n z y W → Plan P R entry exit i (n+1) x y (insert z W)
  | freeRight {i n x y z W} : R z y → (∀ j, z ∉ P j) → z ∉ W →
      Plan P R entry exit i n x z W → Plan P R entry exit i (n+1) x y (insert z W)
  | left {i n x y A B} (s : Spot P) : R x s.center →
      Plan P R entry exit (i+2^n) n s.left s.right A → Plan P R entry exit i n s.center y B →
      Disjoint s.vertices A → Disjoint s.vertices B → Disjoint A B →
      Plan P R entry exit i (n+1) x y (s.vertices ∪ A ∪ B)
  | right {i n x y A B} (s : Spot P) : R s.center y →
      Plan P R entry exit (i+2^n) n s.left s.right A → Plan P R entry exit i n x s.center B →
      Disjoint s.vertices A → Disjoint s.vertices B → Disjoint A B →
      Plan P R entry exit i (n+1) x y (s.vertices ∪ A ∪ B)

def cost (n : ℕ) := 3*(2^n-1)

private theorem cost_succ (n) : cost (n+1) = 2*cost n+3 := by
  have := Nat.two_pow_pos n
  unfold cost
  rw [pow_succ]
  omega

/-- The base level must meet both domination conditions. Each of the next
four levels relaxes one condition, in order: the entry uncovered set, the
exit uncovered set, the entry exceptional set, and the exit exceptional set. -/
def LeftOK (X : Finset V) (A : ℕ → Finset V) (i n : ℕ) (x : V) : Prop :=
  (n < 3 → x ∉ X) ∧ (n = 0 → x ∉ A i)

def RightOK (X : Finset V) (B : ℕ → Finset V) (i n : ℕ) (y : V) : Prop :=
  (n < 4 → y ∉ X) ∧ (n < 2 → y ∉ B i)

/-- Pick three fresh vertices when the candidate lies on a path, one otherwise. -/
private theorem pick [Fintype I] (P : I → List V) (nd : ∀ i, (P i).Nodup)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (N F mid pre post : Finset V)
    (cap : 3*F.card + mid.card + pre.card + post.card + 2*Fintype.card I < N.card) :
    (∃ z ∈ N, z ∉ F ∧ z ∉ mid ∧ ∀ i, z ∉ P i) ∨
    ∃ s : Spot P, s.center ∈ N ∧ Disjoint s.vertices F ∧ s.center ∉ mid ∧ s.left ∉ pre ∧ s.right ∉ post := by
  have h := Thomassen.Linkers.chooseReroutingVertex P nd dis N (F ∪ mid) (F ∪ pre) (F ∪ post) (by
    have := Finset.card_union_le F mid
    have := Finset.card_union_le F pre
    have := Finset.card_union_le F post
    omega)
  obtain ⟨z,hN,hf,h | ⟨i,k,hk,eq,hl,hr⟩⟩ := h
  · exact Or.inl ⟨z,hN,fun h => hf (Finset.mem_union_left _ h),fun h => hf (Finset.mem_union_right _ h),h⟩
  · let s : Spot P := ⟨i,k,hk⟩
    change s.center = z at eq
    subst z
    refine Or.inr ⟨s,hN,?_,fun h => hf (Finset.mem_union_right _ h),
      fun h => hl (Finset.mem_union_right _ h),fun h => hr (Finset.mem_union_right _ h)⟩
    refine Finset.disjoint_left.mpr fun w hw => ?_
    simp only [Spot.vertices,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact fun h => hl (Finset.mem_union_left _ h)
    · exact fun h => hf (Finset.mem_union_left _ h)
    · exact fun h => hr (Finset.mem_union_left _ h)

private def Choice (P : I → List V) (R : V → V → Prop) (X : Finset V) (A B : ℕ → Finset V)
    (i n : ℕ) (x y : V) (F : Finset V) : Prop :=
  (LeftOK X A i n x ∧ RightOK X B i n y) ∨ ∃ (left : Bool) (z : V),
    (if left then R x z else R z y) ∧
    LeftOK X A i n (if left then z else x) ∧ RightOK X B i n (if left then y else z) ∧
    ((z ∉ F ∧ ∀ j, z ∉ P j) ∨ ∃ s : Spot P, s.center = z ∧ Disjoint s.vertices F ∧
      LeftOK X A (i+2^n) n s.left ∧ RightOK X B (i+2^n) n s.right)

private theorem planOfChoices (P : I → List V) (R : V → V → Prop) (X : Finset V)
    (A B : ℕ → Finset V) (entry exit : ℕ → V → Prop) (budget : ℕ)
    (ea : ∀ i x, LeftOK X A i 0 x → entry i x)
    (eb : ∀ i y, RightOK X B i 0 y → exit i y)
    (choice : ∀ i n, i+2^(n+1) ≤ 16 → ∀ x y F, F.card + cost (n+1) ≤ budget →
      LeftOK X A i (n+1) x → RightOK X B i (n+1) y → Choice P R X A B i n x y F)
    (n i : ℕ) (hi : i+2^n ≤ 16) (x y : V) (F : Finset V) (hf : F.card + cost n ≤ budget)
    (hx : LeftOK X A i n x) (hy : RightOK X B i n y) :
    ∃ W, W.card ≤ cost n ∧ Disjoint W F ∧ Plan P R entry exit i n x y W := by
  induction n generalizing i x y F with
  | zero => exact ⟨∅,by simp,by simp,.direct (ea i x hx) (eb i y hy)⟩
  | succ n ih =>
    have room := cost_succ n
    have hindex := hi
    rw [pow_succ] at hindex
    obtain h | ⟨side,z,edge,hx',hy',h | ⟨s,rfl,hfresh,ha,hb⟩⟩ := choice i n hi x y F hf hx hy
    · obtain ⟨W,hc,hd,plan⟩ := ih i (by omega) x y F (by omega) h.1 h.2
      exact ⟨W,by omega,hd,.skip plan⟩
    · obtain ⟨W,hc,hw,plan⟩ := ih i (by omega) _ _ (insert z F)
        (by have := Finset.card_insert_le z F; omega) hx' hy'
      have zn : z ∉ W := fun hz => Finset.disjoint_left.mp hw hz (Finset.mem_insert_self ..)
      refine ⟨insert z W,by have := Finset.card_insert_le z W; omega,
        Finset.disjoint_left.mpr (fun v hv hF => (Finset.mem_insert.mp hv).elim
          (fun eq => h.1 (eq ▸ hF)) (fun hW => Finset.disjoint_left.mp hw hW (Finset.mem_insert_of_mem hF))),?_⟩
      cases side
      · exact .freeRight edge h.2 zn plan
      · exact .freeLeft edge h.2 zn plan
    · obtain ⟨U,uc,ud,repair⟩ := ih (i+2^n) (by omega) s.left s.right (F ∪ s.vertices)
        (by have := Finset.card_union_le F s.vertices; have := s.card; omega) ha hb
      obtain ⟨W,wc,wd,main⟩ := ih i (by omega) _ _ (F ∪ s.vertices ∪ U)
        (by have := Finset.card_union_le F s.vertices; have := Finset.card_union_le (F ∪ s.vertices) U; have := s.card; omega) hx' hy'
      have us : Disjoint s.vertices U := (ud.mono_right Finset.subset_union_right).symm
      have ws : Disjoint s.vertices W := (wd.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
      have uw : Disjoint U W := (wd.mono_right Finset.subset_union_right).symm
      refine ⟨s.vertices ∪ U ∪ W,?_,?_,?_⟩
      · have := Finset.card_union_le s.vertices U
        have := Finset.card_union_le (s.vertices ∪ U) W
        have := s.card
        omega
      · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hfresh,ud.mono_right Finset.subset_union_left⟩,
          wd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)⟩
      · cases side
        · exact .right s edge repair main us ws uw
        · exact .left s edge repair main us ws uw

private theorem chooseWith [Fintype I] (P : I → List V) (nd : ∀ i, (P i).Nodup)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) (R : V → V → Prop) (X : Finset V)
    (A B : ℕ → Finset V) (i n : ℕ) (x y : V) (F N M D E : Finset V) (side : Bool)
    (cap : 3*F.card+3*X.card+M.card+D.card+E.card+2*Fintype.card I < N.card)
    (edge : ∀ z ∈ N, if side then R x z else R z y)
    (main : ∀ z, z ∉ X → z ∉ M → LeftOK X A i n (if side then z else x) ∧
      RightOK X B i n (if side then y else z))
    (pred : ∀ u, u ∉ X → u ∉ D → LeftOK X A (i+2^n) n u)
    (succ : ∀ v, v ∉ X → v ∉ E → RightOK X B (i+2^n) n v) :
    Choice P R X A B i n x y F := by
  have choices := pick P nd dis N F (X ∪ M) (X ∪ D) (X ∪ E) (by
    have := Finset.card_union_le X M
    have := Finset.card_union_le X D
    have := Finset.card_union_le X E
    omega)
  rcases choices with ⟨z,hz,hF,hM,free⟩ | ⟨s,hz,hF,hM,hD,hE⟩
  · obtain ⟨hx,hy⟩ := main z (fun h => hM (Finset.mem_union_left _ h)) (fun h => hM (Finset.mem_union_right _ h))
    exact Or.inr ⟨side,z,edge z hz,hx,hy,Or.inl ⟨hF,free⟩⟩
  · obtain ⟨hx,hy⟩ := main s.center (fun h => hM (Finset.mem_union_left _ h)) (fun h => hM (Finset.mem_union_right _ h))
    exact Or.inr ⟨side,s.center,edge _ hz,hx,hy,Or.inr ⟨s,rfl,hF,
      pred _ (fun h => hD (Finset.mem_union_left _ h)) (fun h => hD (Finset.mem_union_right _ h)),
      succ _ (fun h => hE (Finset.mem_union_left _ h)) (fun h => hE (Finset.mem_union_right _ h))⟩⟩

/-- Plan every exceptional-entry and exceptional-exit repair on the original path
positions. Sixteen direct traversals suffice. At most 45 original vertices are
marked, and no predecessor, stolen vertex or successor is marked twice. -/
theorem planRerouting [Fintype I] [Fintype V] (P : I → List V) (nd : ∀ i, (P i).Nodup)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) (R : V → V → Prop) [DecidableRel R]
    (X : Finset V) (A B : ℕ → Finset V) (entry exit : ℕ → V → Prop)
    (ea : ∀ i x, x ∉ X → x ∉ A i → entry i x) (eb : ∀ i y, y ∉ X → y ∉ B i → exit i y)
    (decrA : Antitone fun i => (A i).card) (decrB : Antitone fun i => (B i).card)
    (cross : ∀ i j, (B j).card ≤ (A i).card)
    (F : Finset V) (x y : V)
    (budget : ℕ) (room : F.card+45 ≤ budget)
    (outDeg : ∀ v, 3*budget+3*X.card+2*Fintype.card I < (Finset.univ.filter (R v)).card)
    (inDeg : ∀ v, 3*budget+3*X.card+2*Fintype.card I < (Finset.univ.filter (fun z => R z v)).card)
    (outBad : ∀ i v, v ∈ A i → 3*budget+3*X.card+3*(A i).card+2*Fintype.card I < (Finset.univ.filter (R v)).card)
    (inBad : ∀ i v, v ∈ B i → 3*budget+3*X.card+2*(B i).card+2*Fintype.card I < (Finset.univ.filter (fun z => R z v)).card) :
    ∃ W, W.card ≤ 45 ∧ Disjoint W F ∧ Plan P R entry exit 0 4 x y W := by
  classical
  apply planOfChoices P R X A B entry exit budget
    (fun i x h => ea i x (h.1 (by decide)) (h.2 rfl))
    (fun i y h => eb i y (h.1 (by decide)) (h.2 (by decide))) _ 4 0 (by decide) x y F room
    (by simp [LeftOK]) (by simp [RightOK])
  intro i n hi x y F hf hx hy
  have fb : F.card ≤ budget := by omega
  have three : n ≤ 3 := by
    by_contra! h
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ n+1 by omega)
    norm_num at he
    omega
  interval_cases n
  · by_cases bad : x ∈ A i
    · have h := outBad i x bad
      have d : (A (i+2^0)).card ≤ (A i).card := decrA (show i ≤ i+2^0 by omega)
      have e := cross i (i+2^0)
      apply chooseWith P nd dis R X A B i 0 x y F (Finset.univ.filter (R x)) (A i) (A (i+2^0)) (B (i+2^0)) true
        (by omega) (fun _ hz => (Finset.mem_filter.mp hz).2)
      · exact fun z hz ha => ⟨⟨fun _ => hz,fun _ => ha⟩,⟨fun _ => hy.1 (by decide),fun _ => hy.2 (by decide)⟩⟩
      · exact fun u hu ha => ⟨fun _ => hu,fun _ => ha⟩
      · exact fun v hv hb => ⟨fun _ => hv,fun _ => hb⟩
    · exact Or.inl ⟨⟨fun _ => hx.1 (by decide),fun _ => bad⟩,
        ⟨fun _ => hy.1 (by decide),fun _ => hy.2 (by decide)⟩⟩
  · by_cases bad : y ∈ B i
    · have h := inBad i y bad
      have d : (B (i+2^1)).card ≤ (B i).card := decrB (show i ≤ i+2^1 by omega)
      apply chooseWith P nd dis R X A B i 1 x y F (Finset.univ.filter fun z => R z y) (B i) ∅ (B (i+2^1)) false
        (by simp only [Finset.card_empty]; omega) (fun _ hz => (Finset.mem_filter.mp hz).2)
      · exact fun z hz hb => ⟨⟨fun _ => hx.1 (by decide),by simp⟩,⟨fun _ => hz,fun _ => hb⟩⟩
      · exact fun u hu _ => ⟨fun _ => hu,by simp⟩
      · exact fun v hv hb => ⟨fun _ => hv,fun _ => hb⟩
    · exact Or.inl ⟨⟨fun _ => hx.1 (by decide),by simp⟩,
        ⟨fun _ => hy.1 (by decide),fun _ => bad⟩⟩
  · have h := outDeg x
    apply chooseWith P nd dis R X A B i 2 x y F (Finset.univ.filter (R x)) ∅ ∅ ∅ true
      (by simp only [Finset.card_empty]; omega) (fun _ hz => (Finset.mem_filter.mp hz).2)
    · exact fun z hz _ => ⟨⟨fun _ => hz,by simp⟩,⟨fun _ => hy.1 (by decide),by simp⟩⟩
    · exact fun u hu _ => ⟨fun _ => hu,by simp⟩
    · exact fun v hv _ => ⟨fun _ => hv,by simp⟩
  · have h := inDeg y
    apply chooseWith P nd dis R X A B i 3 x y F (Finset.univ.filter fun z => R z y) ∅ ∅ ∅ false
      (by simp only [Finset.card_empty]; omega) (fun _ hz => (Finset.mem_filter.mp hz).2)
    · exact fun z hz _ => ⟨by simp [LeftOK],⟨fun _ => hz,by simp⟩⟩
    · exact fun _ _ _ => by simp [LeftOK]
    · exact fun v hv _ => ⟨fun _ => hv,by simp⟩

end Thomassen.Repair

namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T R : V → V → Prop}
variable [DecidableRel T] [DecidableRel R] {X : Finset V} {t : ℕ}

/-- Keep the ordered blocks when reasoning about traversals internal to the gadget. -/
private def insideDominator {m M k} (D : Dominator T m M k)
    (h : ∀ x ∈ D.vertices, ∀ y ∈ D.vertices, T x y → R x y) : Dominator R m M k := by
  have lift (p : List V) (mem : ∀ z ∈ p, z ∈ D.vertices) (hp : p.Pairwise T) : p.Pairwise R :=
    hp.imp_of_mem (fun hx hy => h _ (mem _ hx) _ (mem _ hy))
  refine {
    a := D.a,b := D.b,c := D.c,d := D.d,exceptional := Finset.univ,uncovered := ∅,
    lengths := D.lengths,distinct := D.distinct,
    first := lift _ (fun z hz => List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ hz))) D.first,
    middle := lift _ ?_ D.middle,last := lift _ ?_ D.last,covers := by simp,degree := by simp }
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hz)))
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ hz))
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ hz))
    · exact List.mem_toFinset.mpr (List.mem_append_right _ hz)

private def insideConnector {A B : Set V} (C : Connector T A B)
    (h : ∀ x ∈ C.vertices, ∀ y ∈ C.vertices, T x y → R x y) : Connector R A B :=
  { C with
    paths := fun p hp => by
      have hm {z} (hz : z ∈ p) : z ∈ C.vertices := by
        apply List.mem_toFinset.mpr
        rcases List.mem_append.mp hp with hg | hf
        · exact C.same.mem_iff.mp (List.mem_flatten_of_mem hg hz)
        · exact List.mem_flatten_of_mem hf hz
      exact (C.paths p hp).imp_of_mem_imp (fun x y hx hy => h x (hm hx) y (hm hy)) }

/-- Every endpoint-to-endpoint traversal uses only the reserved arcs, even if all
other arcs inside or outside the linker are removed. -/
theorem protectedHamiltonicity (L : Linker T t X) (reserve : ∀ x y, L.owned x y → R x y)
    (i j : Fin t) {x y : V} (hx : x ∈ (L.indom i).vertices) (hy : y ∈ (L.outdom j).vertices) :
    ∃ p : List V, p.Nodup ∧ p.IsChain R ∧ p.head? = some x ∧ p.getLast? = some y ∧
      ∀ z, z ∈ p ↔ z ∈ L.vertices := by
  have port {v w} (hv : v ∈ L.ports) (hw : w ∈ L.ports) (e : T v w) :=
    reserve _ _ ⟨e,Or.inl ⟨hv,hw⟩⟩
  have core (i : Fin t) {v} (h : v ∈ (L.indom i).vertices ∪ (L.outdom i).vertices ∪ (L.connector i).vertices) :
      v ∈ L.ports := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  have ia i {v} (h : v ∈ (L.indom i).vertices) := core i (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have ob i {v} (h : v ∈ (L.outdom i).vertices) := core i (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have co i {v} (h : v ∈ (L.connector i).vertices) := core i (Finset.mem_union_right _ h)
  have ep (j : Fin (5*t)) {v} (h : v ∈ (L.path j).head?.toFinset ∪ (L.path j).getLast?.toFinset) :
      v ∈ L.ports := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩)
  let A i := insideDominator (L.indom i) (fun x hx y hy => port (ia i hx) (ia i hy))
  let B i := insideDominator (R := fun x y => R y x) (L.outdom i) (fun x hx y hy => port (ob i hy) (ob i hx))
  let C i := insideConnector (L.connector i) (fun x hx y hy => port (co i hx) (co i hy))
  let P : LinkerParts R t := ⟨A,B,C,L.path⟩
  have parts k : P.part k = L.part k := by rcases k with (_ | _) | (_ | _) <;> rfl
  let L' : Linker R t Finset.univ := {
    toLinkerParts := P,disjoint := fun i j h => by rw [parts,parts]; exact L.disjoint i j h,
    inException := fun _ => ⟨rfl,Finset.subset_univ _⟩,outException := fun _ => ⟨rfl,Finset.subset_univ _⟩,
    connectorException := fun _ => Finset.subset_univ _,through := fun j => ⟨(L.through j).1,(L.through j).2.1,
      List.isChain_iff_getElem.mpr (fun k hk => reserve _ _ ⟨List.isChain_iff_getElem.mp (L.through j).2.2 k hk,
        Or.inr ⟨j,k,hk,rfl,rfl⟩⟩)⟩,
    inOrder := fun _ _ _ => le_rfl,outOrder := fun _ _ _ => le_rfl,comparison := Or.inl (fun _ _ => le_rfl),
    fromSink := fun i j p hp v hv w hw => port (co j (List.mem_toFinset.mpr (List.mem_flatten_of_mem hp (List.mem_of_mem_getLast? hv))))
      (ia i (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hw)))))
      (L.fromSink i j p hp v hv w hw),
    toSource := fun i j p hp v hv w hw => port
      (ob i (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hv)))))
      (co j (List.mem_toFinset.mpr (List.mem_flatten_of_mem hp (List.mem_of_mem_head? hw)))) (L.toSource i j p hp v hv w hw),
    toPath := fun i j v hv w hw => port (ia i (List.mem_toFinset.mpr (List.mem_append_right _ hv)))
      (ep j (Finset.mem_union_left _ (Option.mem_toFinset.mpr hw))) (L.toPath i j v hv w hw),
    fromPath := fun i j v hv w hw => port (ep j (Finset.mem_union_right _ (Option.mem_toFinset.mpr hv)))
      (ob i (List.mem_toFinset.mpr (List.mem_append_right _ hw))) (L.fromPath i j v hv w hw) }
  obtain ⟨p,nd,ch,head,last,mem⟩ := linkerHamiltonicity L' i j hx hy
  have eq : L'.vertices = L.vertices := by
    change Finset.univ.biUnion P.part = Finset.univ.biUnion L.part
    rw [funext parts]
  exact ⟨p,nd,ch,head,last,fun z => (mem z).trans (by rw [eq])⟩

end Thomassen.Linkers

namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T R : V → V → Prop} [DecidableRel T] [DecidableRel R]
variable {X : Finset V}

private theorem degreeLoss (hl : ∀ x, ¬T x x) (ht : ∀ x y, x ≠ y → (T x y ↔ ¬T y x))
    (hRT : ∀ x y, R x y → T x y) {d : ℕ}
    (missing : ∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (v : V) : (Finset.univ.filter (T v)).card ≤ (Finset.univ.filter (R v)).card + d := by
  obtain ⟨S,hs,edges⟩ := missing v
  have sub : Finset.univ.filter (T v) ⊆ Finset.univ.filter (R v) ∪ S := by
    intro w hw
    by_cases h : w ∈ S
    · exact Finset.mem_union_right _ h
    · have e := (Finset.mem_filter.mp hw).2
      have ne : w ≠ v := fun eq => hl v (eq ▸ e)
      have r := (edges w ne h).resolve_right (fun r => ((ht v w ne.symm).1 e) (hRT _ _ r))
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hs _))

/-- In the orientation where the entry uncovered sets are larger, construct a repair
plan with actual surviving entry and exit edges. The common exception is enlarged
to account for missing domination edges in the sparse graph. -/
theorem linkerRepairPlan {I : Type} [Fintype I] (L : Linker T 16 X)
    (hl : ∀ x, ¬T x x) (ht : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) (hRT : ∀ x y, R x y → T x y)
    {d : ℕ} (missing : ∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (order : ∀ i j, (L.outdom j).uncovered.card ≤ (L.indom i).uncovered.card)
    (P : I → List V) (nd : ∀ i, (P i).Nodup) (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (F : Finset V) (x y : V)
    (s : ℕ) (large : 2*(3*(F.card+45)+3*(X.card+512*d)+2*Fintype.card I+d+1) ≤ s)
    (deg : ∀ v, s ≤ (Finset.univ.filter (T v)).card ∧ s ≤ (Finset.univ.filter (fun w => T w v)).card) :
    let index := fun n : ℕ => (⟨min n 15,by omega⟩ : Fin 16)
    ∃ W, W.card ≤ 45 ∧ Disjoint W F ∧ Thomassen.Repair.Plan P R
      (fun n a => ∃ z ∈ (L.indom (index n)).vertices, R a z)
      (fun n b => ∃ z ∈ (L.outdom (index n)).vertices, R z b) 0 4 x y W := by
  classical
  let index (n : ℕ) : Fin 16 := ⟨min n 15,by omega⟩
  have revMissing v : ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R w v ∨ R v w := by
    obtain ⟨S,hs,hS⟩ := missing v
    exact ⟨S,hs,fun w ne hw => (hS w ne hw).symm⟩
  choose A aBound aGood using fun i => lostDomination hRT ht missing hl (L.indom i)
  choose B bBound bGood using fun i => lostDomination (T := fun u w => T w u)
    (R := fun u w => R w u) (fun u w => hRT w u) (fun u w ne => ht w u ne.symm) revMissing hl (L.outdom i)
  let Z := X ∪ Finset.univ.biUnion A ∪ Finset.univ.biUnion B
  have zcap : Z.card ≤ X.card+512*d := by
    have a := Finset.card_biUnion_le_card_mul Finset.univ A (2*8*d) (fun i _ => aBound i)
    have b := Finset.card_biUnion_le_card_mul Finset.univ B (2*8*d) (fun i _ => bBound i)
    have := Finset.card_union_le X (Finset.univ.biUnion A)
    have := Finset.card_union_le (X ∪ Finset.univ.biUnion A) (Finset.univ.biUnion B)
    simp only [Finset.card_univ,Fintype.card_fin] at a b
    dsimp only [Z]
    omega
  have xz : X ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_left
  have az i : A i ⊆ Z := (Finset.subset_biUnion_of_mem A (Finset.mem_univ i)).trans
    (Finset.subset_union_right.trans Finset.subset_union_left)
  have bz i : B i ⊆ Z := (Finset.subset_biUnion_of_mem B (Finset.mem_univ i)).trans Finset.subset_union_right
  have mid {m M p} {D : Dominator T m M p} {v} (h : v ∈ D.b ++ D.c) : v ∈ D.vertices := by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
    · exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ h))
  have mono : Monotone index := fun _ _ h => min_le_min_right _ h
  have outLoss := degreeLoss hl ht hRT missing
  have inLoss := degreeLoss (T := fun u w => T w u) (R := fun u w => R w u) hl
    (fun u w ne => ht w u ne.symm) (fun u w => hRT w u) revMissing
  apply Thomassen.Repair.planRerouting P nd dis R Z (fun n => (L.indom (index n)).uncovered)
    (fun n => (L.outdom (index n)).uncovered) _ _ ?_ ?_
    (L.inOrder.comp_monotone mono) (L.outOrder.comp_monotone mono) (fun _ _ => order _ _) F x y (F.card+45) le_rfl
  · intro v
    have := outLoss v
    have := (deg v).1
    omega
  · intro v
    have := inLoss v
    have := (deg v).2
    omega
  · intro n v hv
    have h := (L.indom (index n)).degree v hv
    have := outLoss v
    have := (deg v).1
    omega
  · intro n v hv
    have h := (L.outdom (index n)).degree v hv
    have := inLoss v
    have := (deg v).2
    omega
  · intro n v hv hu
    let i := index n
    obtain ⟨w,hw,e⟩ := aGood i v (fun h => hv (xz ((L.inException i).1 ▸ h))) hu
      (fun h => hv (xz ((L.inException i).2 h))) (fun h => hv (az i h))
    exact ⟨w,mid hw,e⟩
  · intro n v hv hu
    let i := index n
    obtain ⟨w,hw,e⟩ := bGood i v (fun h => hv (xz ((L.outException i).1 ▸ h))) hu
      (fun h => hv (xz ((L.outException i).2 h))) (fun h => hv (bz i h))
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨w,List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hw))),e⟩
    · exact ⟨w,List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ hw)),e⟩

end Thomassen.Linkers

namespace Thomassen.Repair

variable {V I : Type} [DecidableEq V] {P : I → List V} {R : V → V → Prop} {entry exit : ℕ → V → Prop}

/-- A direct traversal of one linker unit, with vertices taken from the old
paths attached before and after it. The two external endpoints remain separate. -/
structure Duty (V : Type) where
  anchor : ℕ
  pre : List V
  post : List V

def Duty.Ready (d : Duty V) (R : V → V → Prop) (entry exit : ℕ → V → Prop) (x y : V) : Prop :=
  (x :: d.pre).IsChain R ∧ (d.post ++ [y]).IsChain R ∧
  (∀ z ∈ (x :: d.pre).getLast?, entry d.anchor z) ∧
  ∀ z ∈ (d.post ++ [y]).head?, exit d.anchor z

def Duty.stolen (d : Duty V) := d.pre ++ d.post

omit [DecidableEq V] in
private theorem addLeft {d : Duty V} {x y z} (edge : R x z) (h : d.Ready R entry exit z y) :
    ({d with pre := z :: d.pre}).Ready R entry exit x y := by
  exact ⟨List.isChain_cons_cons.mpr ⟨edge,h.1⟩,h.2.1,by
    rw [List.getLast?_cons_of_ne_nil (by simp : z :: d.pre ≠ [])]
    exact h.2.2.1,h.2.2.2⟩

omit [DecidableEq V] in
private theorem addRight {d : Duty V} {x y z} (edge : R z y) (h : d.Ready R entry exit x z) :
    ({d with post := d.post ++ [z]}).Ready R entry exit x y := by
  refine ⟨h.1,h.2.1.append (by simp) (by rw [List.getLast?_concat]; simpa using edge),h.2.2.1,?_⟩
  change ∀ w ∈ ((d.post ++ [z]) ++ [y]).head?, exit d.anchor w
  rw [List.head?_append_of_ne_nil _ (by simp)]
  exact h.2.2.2

/-- The root path and a list of repairs of the original path family. -/
structure Schedule (P : I → List V) where
  main : Duty V
  fixes : List (Spot P × Duty V)

def Schedule.anchors (s : Schedule P) := s.main.anchor :: s.fixes.map (fun f => f.2.anchor)

def Schedule.stolen (s : Schedule P) := s.main.stolen ++ s.fixes.flatMap (fun f => f.2.stolen)

structure Schedule.Valid (s : Schedule P) (R : V → V → Prop) (entry exit : ℕ → V → Prop)
    (i n : ℕ) (x y : V) (W : Finset V) : Prop where
  mainReady : s.main.Ready R entry exit x y
  repairsReady : ∀ f ∈ s.fixes, f.2.Ready R entry exit f.1.left f.1.right
  distinctAnchors : s.anchors.Nodup
  bounds : ∀ a ∈ s.anchors, i ≤ a ∧ a < i+2^n
  distinctStolen : s.stolen.Nodup
  stolenIn : ∀ z ∈ s.stolen, z ∈ W
  fixesIn : ∀ f ∈ s.fixes, f.1.vertices ⊆ W
  exactlyRemoved : ∀ j z, z ∈ P j → (z ∈ s.stolen ↔ ∃ f ∈ s.fixes, f.1.center = z)
  disjointHoles : s.fixes.Pairwise (fun f g => Disjoint f.1.vertices g.1.vertices)

private def Duty.extend (side : Bool) (z : V) (d : Duty V) :=
  if side then {d with pre := z :: d.pre} else {d with post := d.post ++ [z]}

omit [DecidableEq V] in
private theorem extendedReady {d : Duty V} (side : Bool) {x y z : V} (edge : if side then R x z else R z y)
    (h : d.Ready R entry exit (if side then z else x) (if side then y else z)) :
    (d.extend side z).Ready R entry exit x y := by
  cases side
  · exact addRight edge h
  · exact addLeft edge h

omit [DecidableEq V] in
private theorem extendAnch (s : Schedule P) (side : Bool) (z) :
    ({s with main := s.main.extend side z}).anchors = s.anchors := by cases side <;> rfl

omit [DecidableEq V] in
private theorem extendStolen (s : Schedule P) (side : Bool) (z) :
    ({s with main := s.main.extend side z}).stolen.Perm (z :: s.stolen) := by
  cases side
  · unfold Schedule.stolen Duty.stolen Duty.extend
    simp only [Bool.false_eq_true,if_false,List.append_assoc,List.singleton_append]
    simpa only [List.append_assoc] using (List.perm_middle (a := z) (l₁ := s.main.pre ++ s.main.post)
      (l₂ := s.fixes.flatMap fun f => f.2.pre ++ f.2.post))
  · exact List.Perm.refl _

private theorem freeSchedule {s : Schedule P} {i n x y z W} (side : Bool)
    (edge : if side then R x z else R z y) (free : ∀ j, z ∉ P j) (zn : z ∉ W)
    (h : s.Valid R entry exit i n (if side then z else x) (if side then y else z) W) :
    ({s with main := s.main.extend side z}).Valid R entry exit i (n+1) x y (insert z W) := by
  have pp := extendStolen s side z
  have eq := extendAnch s side z
  refine ⟨extendedReady side edge h.mainReady,h.repairsReady,eq.symm ▸ h.distinctAnchors,?_,
    pp.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hz => zn (h.stolenIn z hz),h.distinctStolen⟩),?_,?_,?_,h.disjointHoles⟩
  · intro a ha
    have := h.bounds a (eq ▸ ha)
    rw [pow_succ]
    omega
  · intro v hv
    rcases List.mem_cons.mp (pp.mem_iff.mp hv) with rfl | hv
    · exact Finset.mem_insert_self ..
    · exact Finset.mem_insert_of_mem (h.stolenIn v hv)
  · exact fun f hf _ hv => Finset.mem_insert_of_mem (h.fixesIn f hf hv)
  · intro j v hv
    rw [pp.mem_iff,List.mem_cons]
    exact ⟨fun h' => (h.exactlyRemoved j v hv).1 (h'.resolve_left (fun eq => free j (eq ▸ hv))),
      fun h' => Or.inr ((h.exactlyRemoved j v hv).2 h')⟩

private theorem occupiedSchedule {primary patch : Schedule P} {i n x y U W} (s : Spot P) (side : Bool)
    (edge : if side then R x s.center else R s.center y)
    (hp : patch.Valid R entry exit (i+2^n) n s.left s.right U)
    (hm : primary.Valid R entry exit i n (if side then s.center else x) (if side then y else s.center) W)
    (su : Disjoint s.vertices U) (sw : Disjoint s.vertices W) (uw : Disjoint U W) :
    ∃ S : Schedule P, S.Valid R entry exit i (n+1) x y (s.vertices ∪ U ∪ W) := by
  let S : Schedule P := ⟨primary.main.extend side s.center,primary.fixes ++ (s,patch.main) :: patch.fixes⟩
  have anchors : S.anchors = primary.anchors ++ patch.anchors := by
    cases side <;> simp [S,Schedule.anchors,Duty.extend]
  have stolen : S.stolen.Perm (s.center :: (primary.stolen ++ patch.stolen)) := by
    have h := (extendStolen primary side s.center).append_right patch.stolen
    simpa only [S,Schedule.stolen,List.flatMap_append,List.flatMap_cons,List.cons_append,List.append_assoc] using h
  have ss : s.center ∈ s.vertices := by simp [Spot.vertices]
  have sc := Finset.disjoint_left.mp sw ss
  have sc' := Finset.disjoint_left.mp su ss
  have Wsub : W ⊆ s.vertices ∪ U ∪ W := Finset.subset_union_right
  have Usub : U ⊆ s.vertices ∪ U ∪ W := Finset.subset_union_right.trans Finset.subset_union_left
  have Ssub : s.vertices ⊆ s.vertices ∪ U ∪ W := Finset.subset_union_left.trans Finset.subset_union_left
  have fmem (f) : f ∈ S.fixes ↔ f ∈ primary.fixes ∨ f = (s,patch.main) ∨ f ∈ patch.fixes := by simp [S]
  have anchorsDis (a) (ha : a ∈ primary.anchors) (b) (hb : b ∈ patch.anchors) : a ≠ b := by
    have := hm.bounds a ha
    have := hp.bounds b hb
    omega
  refine ⟨S,extendedReady side edge hm.mainReady,?_,anchors.symm ▸ List.nodup_append.mpr
    ⟨hm.distinctAnchors,hp.distinctAnchors,anchorsDis⟩,?_,stolen.nodup_iff.mpr ?_,?_,?_,?_,?_⟩
  · intro f hf
    rcases (fmem f).1 hf with h | rfl | h
    · exact hm.repairsReady f h
    · exact hp.mainReady
    · exact hp.repairsReady f h
  · intro a ha
    rw [anchors] at ha
    rw [pow_succ]
    rcases List.mem_append.mp ha with ha | ha
    · have := hm.bounds a ha; omega
    · have := hp.bounds a ha; omega
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨hm.distinctStolen,hp.distinctStolen,?_⟩⟩
    · exact fun h => (List.mem_append.mp h).elim (fun v => sc (hm.stolenIn _ v)) (fun v => sc' (hp.stolenIn _ v))
    · intro u hu v hv eq
      subst v
      exact Finset.disjoint_left.mp uw (hp.stolenIn _ hv) (hm.stolenIn _ hu)
  · intro z hz
    rcases List.mem_cons.mp (stolen.mem_iff.mp hz) with rfl | h
    · exact Ssub ss
    · exact (List.mem_append.mp h).elim (fun h => Wsub (hm.stolenIn _ h)) (fun h => Usub (hp.stolenIn _ h))
  · intro f hf
    rcases (fmem f).1 hf with h | rfl | h
    · exact (hm.fixesIn f h).trans Wsub
    · exact Ssub
    · exact (hp.fixesIn f h).trans Usub
  · intro j z hz
    rw [stolen.mem_iff,List.mem_cons,List.mem_append,hm.exactlyRemoved j z hz,hp.exactlyRemoved j z hz]
    constructor
    · rintro (rfl | ⟨f,h,eq⟩ | ⟨f,h,eq⟩)
      · exact ⟨_,(fmem _).2 (Or.inr (Or.inl rfl)),rfl⟩
      · exact ⟨f,(fmem _).2 (Or.inl h),eq⟩
      · exact ⟨f,(fmem _).2 (Or.inr (Or.inr h)),eq⟩
    · rintro ⟨f,hf,eq⟩
      rcases (fmem f).1 hf with h | rfl | h
      · exact Or.inr (Or.inl ⟨f,h,eq⟩)
      · exact Or.inl eq.symm
      · exact Or.inr (Or.inr ⟨f,h,eq⟩)
  · apply List.pairwise_append.mpr
    refine ⟨hm.disjointHoles,List.pairwise_cons.mpr ⟨fun g hg => su.mono_right (hp.fixesIn g hg),hp.disjointHoles⟩,?_⟩
    intro f hf g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact sw.symm.mono_left (hm.fixesIn f hf)
    · exact uw.symm.mono (hm.fixesIn f hf) (hp.fixesIn g h)

/-- Extract the individual traversals, the ordered stolen vertices on each, and
one repair duty for each occupied position, with all disjointness guarantees. -/
theorem Plan.schedule {i n x y W} (p : Plan P R entry exit i n x y W) :
    ∃ S : Schedule P, S.Valid R entry exit i n x y W := by
  induction p with
  | direct hx hy =>
    exact ⟨⟨⟨_,[],[]⟩,[]⟩,⟨by simpa [Duty.Ready] using And.intro hx hy,by simp,
      by simp [Schedule.anchors],by simp [Schedule.anchors],by simp [Schedule.stolen,Duty.stolen],
      by simp [Schedule.stolen,Duty.stolen],by simp,by simp [Schedule.stolen,Duty.stolen],by simp⟩⟩
  | skip h ih =>
    obtain ⟨S,s⟩ := ih
    exact ⟨S,{s with bounds := fun a ha => by have := s.bounds a ha; rw [pow_succ]; omega}⟩
  | freeLeft e free fresh _ ih =>
    obtain ⟨S,s⟩ := ih
    exact ⟨_,freeSchedule true e free fresh s⟩
  | freeRight e free fresh _ ih =>
    obtain ⟨S,s⟩ := ih
    exact ⟨_,freeSchedule false e free fresh s⟩
  | left s e _ _ hu hw dis ip im =>
    obtain ⟨p,hp⟩ := ip
    obtain ⟨m,hm⟩ := im
    exact occupiedSchedule s true e hp hm hu hw dis
  | right s e _ _ hu hw dis ip im =>
    obtain ⟨p,hp⟩ := ip
    obtain ⟨m,hm⟩ := im
    exact occupiedSchedule s false e hp hm hu hw dis

end Thomassen.Repair

namespace Thomassen.Repair

/-- Allocate five through paths to each repair in order. An allocated path has no
pending hole: every hole on it belongs to a strictly earlier repair. The final
root traversal retains five paths for every remaining linker unit. -/
theorem allocateThroughPaths {J : Type} [DecidableEq J] (m t : ℕ) (hm : m < t)
    (S : Finset J) (size : S.card = 5*t) (hole : Fin m → Option J) :
    ∃ (Q : Fin m → Finset J) (root : Finset J),
      (∀ i, (Q i).card = 5 ∧ Q i ⊆ S ∧ Disjoint (Q i) root ∧
        ∀ j, i ≤ j → ∀ p ∈ Q i, hole j ≠ some p) ∧
      (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      root.card = 5*(t-m) ∧ root ∪ Finset.univ.biUnion Q = S := by
  classical
  induction m generalizing t S with
  | zero => exact ⟨Fin.elim0,S,fun i => i.elim0,fun i => i.elim0,by simpa using size,by simp⟩
  | succ m ih =>
    let used := Finset.univ.biUnion fun i => (hole i).toFinset
    have card : used.card ≤ m+1 := by
      have h (i) (_ : i ∈ (Finset.univ : Finset (Fin (m+1)))) : (hole i).toFinset.card ≤ 1 := by
        cases hole i <;> simp
      simpa [used] using Finset.card_biUnion_le_card_mul Finset.univ _ 1 h
    have room := Finset.le_card_sdiff used S
    obtain ⟨F,hF,cF⟩ := Finset.exists_subset_card_eq (show 5 ≤ (S \ used).card by omega)
    have FS : F ⊆ S := hF.trans Finset.sdiff_subset
    let rest := S \ F
    have rs : rest.card = 5*(t-1) := by
      rw [show rest.card = S.card-F.card from Finset.card_sdiff_of_subset FS,size,cF]
      omega
    obtain ⟨Q,U,hq,dis,uc,cover⟩ := ih (t-1) (by omega) rest rs (fun j => hole j.succ)
    have subU : U ⊆ rest := by rw [← cover]; exact Finset.subset_union_left
    have fresh {v} (hv : v ∈ F) (hr : v ∈ rest) := (Finset.mem_sdiff.mp hr).2 hv
    refine ⟨Fin.cons F Q,U,?_,?_,by omega,?_⟩
    · refine Fin.forall_fin_succ.mpr ⟨?_,?_⟩
      · refine ⟨cF,FS,Finset.disjoint_left.mpr (fun v hv hu => fresh hv (subU hu)),?_⟩
        intro j _ p hp eq
        apply (Finset.mem_sdiff.mp (hF hp)).2
        exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,by simp [eq]⟩
      · intro i
        obtain ⟨ci,si,di,hi⟩ := hq i
        refine ⟨ci,si.trans Finset.sdiff_subset,di,?_⟩
        intro j
        refine Fin.cases ?_ (fun j => ?_) j
        · intro h
          change i.val+1 ≤ 0 at h
          omega
        · exact fun h => hi j (Fin.succ_le_succ_iff.mp h)
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · exact fun h => (h rfl).elim
      · exact fun _ => Finset.disjoint_left.mpr (fun v hv hq' => fresh hv ((hq _).2.1 hq'))
      · exact fun _ => Finset.disjoint_left.mpr (fun v hq' hv => fresh hv ((hq _).2.1 hq'))
      · exact fun h => dis _ _ (fun eq => h (congrArg Fin.succ eq))
    · ext z
      have hrest : (z ∈ U ∨ ∃ i, z ∈ Q i) ↔ z ∈ rest := by
        rw [← cover]; simp
      simp only [Finset.mem_union,Finset.mem_biUnion,Finset.mem_univ,true_and,Fin.exists_fin_succ,
        Fin.cons_zero,Fin.cons_succ]
      have hzF : z ∈ F → z ∈ S := fun hz => FS hz
      simp only [rest,Finset.mem_sdiff] at hrest
      tauto

end Thomassen.Repair

namespace Thomassen.Linkers

variable {V : Type} {T : V → V → Prop}

private theorem reverseMembers (l : List (List V)) : (l.map List.reverse).flatten.Perm l.flatten := by
  induction l with
  | nil => exact .nil
  | cons p l ih => exact (List.reverse_perm p).append ih

def Connector.reverse {A B : Set V} (C : Connector T A B) : Connector (fun x y => T y x) B A where
  five := C.five.map List.reverse
  four := C.four.map List.reverse
  sizeFive := by simpa using C.sizeFive
  sizeFour := by simpa using C.sizeFour
  size := (reverseMembers C.five).length_eq.trans_le C.size
  distinct := (reverseMembers C.five).nodup_iff.mpr C.distinct
  same := (reverseMembers C.four).trans (C.same.trans (reverseMembers C.five).symm)
  starts := by simpa [List.map_map,Function.comp_def] using C.ends
  ends := by simpa [List.map_map,Function.comp_def] using C.starts
  paths p hp := by
    rw [← List.map_append] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact List.isChain_reverse.mpr (C.paths q hq)
  terminals p hp := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,hx,y,hy,head,last,ne⟩ := C.terminals q hq
    exact ⟨y,hy,x,hx,by simpa using last,by simpa using head,ne.symm⟩

variable [Fintype V] [DecidableEq V] [DecidableRel T] {X : Finset V} {t : ℕ}

private def oppositeIndex : LinkerIndex t → LinkerIndex t
  | .inl a => .inl a.swap
  | .inr a => .inr a

private theorem opposite_inj : Function.Injective (@oppositeIndex t) := by
  have invol (i : LinkerIndex t) : oppositeIndex (oppositeIndex i) = i := by
    rcases i with (i | i) | i <;> rfl
  exact Function.LeftInverse.injective invol

def Linker.reverse (L : Linker T t X) : Linker (fun x y => T y x) t X := by
  let P : LinkerParts (fun x y => T y x) t := ⟨L.outdom,L.indom,fun i => (L.connector i).reverse,fun j => (L.path j).reverse⟩
  have parts (i : LinkerIndex t) : P.part i = L.part (oppositeIndex i) := by
    rcases i with (i | i) | (i | i)
    · rfl
    · rfl
    · ext z
      exact List.mem_toFinset.trans ((reverseMembers (L.connector i).five).mem_iff.trans List.mem_toFinset.symm)
    · exact List.toFinset_reverse ..
  refine {
    toLinkerParts := P,disjoint := fun i j ne => by rw [parts,parts]; exact L.disjoint _ _ (opposite_inj.ne ne),
    inException := L.outException,outException := L.inException,
    connectorException := fun i => by change P.part (.inr (.inl i)) ⊆ _; rw [parts]; exact L.connectorException _,
    through := fun j => ⟨by simpa [P] using (L.through j).1,by simpa [P] using (L.through j).2.1,List.isChain_reverse.mpr (L.through j).2.2⟩,
    inOrder := L.outOrder,outOrder := L.inOrder,comparison := ?_,
    fromSink := ?_,toSource := ?_,toPath := ?_,fromPath := ?_ }
  · rcases L.comparison with h | h
    · exact Or.inr (fun i j => h j i)
    · exact Or.inl (fun i j => h j i)
  · intro i j p hp v hv w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact L.toSource i j q hq w hw v (by simpa using hv)
  · intro i j p hp v hv w hw
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact L.fromSink i j q hq w (by simpa using hw) v hv
  · intro i j v hv w hw
    exact L.fromPath i j w (by simpa [P] using hw) v hv
  · intro i j v hv w hw
    exact L.toPath i j w hw v (by simpa [P] using hv)

end Thomassen.Linkers

namespace Thomassen.Linkers

open Thomassen.Repair

def ReadyRepairs {V J : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    [DecidableRel T] {X : Finset V} (L : Linker T 16 X) (R : V → V → Prop)
    (P : J ⊕ Fin 80 → List V) (F : Finset V) (x y : V) : Prop :=
    let idx := fun n : ℕ => (⟨min n 15,by omega⟩ : Fin 16)
    ∃ (W : Finset V) (S : Schedule P), W.card ≤ 45 ∧ Disjoint W F ∧
      S.Valid R (fun n a => ∃ z ∈ (L.indom (idx n)).vertices, R a z)
        (fun n b => ∃ z ∈ (L.outdom (idx n)).vertices, R z b) 0 4 x y W ∧
      ∃ (Q : Fin S.fixes.length → Finset (Fin 80)) (root : Finset (Fin 80)),
        (∀ i, (Q i).card = 5 ∧ Disjoint (Q i) root ∧
          ∀ j, i ≤ j → ∀ p ∈ Q i, (S.fixes.get j).1.path ≠ Sum.inr p) ∧
        (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧ root.card = 5*(16-S.fixes.length) ∧
        root ∪ Finset.univ.biUnion Q = Finset.univ

/-- A repair is assigned five through paths. If any assigned path has a marked
hole, that hole's repair is strictly earlier in the schedule. This permits the
actual splices to be carried out in list order. -/
theorem scheduledLinkerRepairs {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
    {T R : V → V → Prop} [DecidableRel T] [DecidableRel R] {X : Finset V}
    (L : Linker T 16 X) (hl : ∀ x, ¬T x x)
    (ht : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) (hRT : ∀ x y, R x y → T x y)
    {d : ℕ} (missing : ∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (order : ∀ i j, (L.outdom j).uncovered.card ≤ (L.indom i).uncovered.card)
    (P : J ⊕ Fin 80 → List V) (nd : ∀ i, (P i).Nodup)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) (F : Finset V) (x y : V)
    (s : ℕ) (large : 2*(3*(F.card+45)+3*(X.card+512*d)+2*Fintype.card (J ⊕ Fin 80)+d+1) ≤ s)
    (deg : ∀ v, s ≤ (Finset.univ.filter (T v)).card ∧ s ≤ (Finset.univ.filter (fun w => T w v)).card) :
    ReadyRepairs L R P F x y := by
  classical
  obtain ⟨W,small,fresh,plan⟩ := linkerRepairPlan L hl ht hRT missing order P nd dis F x y s large deg
  obtain ⟨S,cert⟩ := plan.schedule
  have sub : S.anchors.toFinset ⊆ Finset.range 16 := by
    intro a ha
    exact Finset.mem_range.mpr ((cert.bounds a (List.mem_toFinset.mp ha)).2)
  have count := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup cert.distinctAnchors,Finset.card_range] at count
  simp only [Schedule.anchors,List.length_cons,List.length_map] at count
  let loc (i : Fin S.fixes.length) := (S.fixes.get i).1.path
  let hole (i : Fin S.fixes.length) : Option (Fin 80) := (loc i).getRight?
  obtain ⟨Q,root,hq,qs,rs,cover⟩ := allocateThroughPaths S.fixes.length 16 (by omega)
    (Finset.univ : Finset (Fin 80)) (by simp) hole
  refine ⟨W,S,small,fresh,cert,Q,root,fun i => ⟨(hq i).1,(hq i).2.2.1,?_⟩,qs,rs,cover⟩
  intro j le p hp he
  apply (hq i).2.2.2 j le p hp
  change (loc j).getRight? = some p
  change loc j = Sum.inr p at he
  rw [he]
  rfl

/-- The comparison axiom of a linker always provides a schedule in the forward
or reversed path family. The reversed orientation swaps the two terminals. -/
theorem scheduleEitherDirection {V J : Type} [Fintype V] [Fintype J] [DecidableEq V]
    {T R : V → V → Prop} [DecidableRel T] [DecidableRel R] {X : Finset V}
    (L : Linker T 16 X) (hl : ∀ x, ¬T x x)
    (ht : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) (hRT : ∀ x y, R x y → T x y)
    {d : ℕ} (missing : ∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (P : J ⊕ Fin 80 → List V) (nd : ∀ i, (P i).Nodup)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) (F : Finset V) (x y : V)
    (s : ℕ) (large : 2*(3*(F.card+45)+3*(X.card+512*d)+2*Fintype.card (J ⊕ Fin 80)+d+1) ≤ s)
    (deg : ∀ v, s ≤ (Finset.univ.filter (T v)).card ∧ s ≤ (Finset.univ.filter (fun w => T w v)).card) :
    ReadyRepairs L R P F x y ∨ ReadyRepairs L.reverse (fun u v => R v u) (fun j => (P j).reverse) F y x := by
  rcases L.comparison with h | h
  · right
    apply scheduledLinkerRepairs L.reverse hl (fun u w ne => ht w u ne.symm) (fun u w => hRT w u)
      (d := d) _ (fun i j => h j i) _ (fun j => by simpa using nd j) _ F y x s large (fun v => (deg v).symm)
    · intro v
      obtain ⟨S,hs,good⟩ := missing v
      exact ⟨S,hs,fun w ne hw => (good w ne hw).symm⟩
    · intro i j ne z hi hj
      exact dis i j ne z (List.mem_reverse.mp hi) (List.mem_reverse.mp hj)
  · exact Or.inl (scheduledLinkerRepairs L hl ht hRT missing h P nd dis F x y s large deg)

end Thomassen.Linkers

namespace Thomassen.Linkers

variable {V : Type} [Fintype V] [DecidableEq V] {T R : V → V → Prop} [DecidableRel T] [DecidableRel R]
variable {X : Finset V} {t : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem pathNonempty {p q : List V} (hn : p ≠ []) (head : q.head? = p.head?) : q ≠ [] := by
  intro he
  subst q
  cases p <;> simp_all

/-- Replace the through paths of a linker, retaining their endpoints. The new
paths may visit vertices that were internal to a previously consumed linker. -/
def Linker.repath (L : Linker T t X) (Q : Fin (5*t) → List V)
    (head : ∀ j, (Q j).head? = (L.path j).head?) (last : ∀ j, (Q j).getLast? = (L.path j).getLast?)
    (nd : ∀ j, (Q j).Nodup) (ch : ∀ j, (Q j).IsChain T)
    (outside : ∀ j z, z ∈ Q j → z ∉ L.essential)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j) : Linker T t X := by
  let P : LinkerParts T t := {L.toLinkerParts with path := Q}
  have es i {z} (h : z ∈ (L.indom i).vertices ∪ (L.outdom i).vertices ∪ (L.connector i).vertices) :
      z ∈ L.essential := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have ia i {z} (h : z ∈ (L.indom i).vertices) := es i (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have ob i {z} (h : z ∈ (L.outdom i).vertices) := es i (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have co i {z} (h : z ∈ (L.connector i).vertices) := es i (Finset.mem_union_right _ h)
  refine {
    toLinkerParts := P,disjoint := ?_,inException := L.inException,outException := L.outException,
    connectorException := L.connectorException,through := fun j => ⟨pathNonempty (L.through j).1 (head j),nd j,ch j⟩,
    inOrder := L.inOrder,outOrder := L.outOrder,comparison := L.comparison,
    fromSink := L.fromSink,toSource := L.toSource,
    toPath := fun i j v hv w hw => L.toPath i j v hv w (head j ▸ hw),
    fromPath := fun i j v hv => L.fromPath i j v (last j ▸ hv) }
  intro i j ne
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    first | exact L.disjoint _ _ ne | apply Finset.disjoint_left.mpr
  · exact fun z hi hj => outside j z (List.mem_toFinset.mp hj) (ia i hi)
  · exact fun z hi hj => outside j z (List.mem_toFinset.mp hj) (ob i hi)
  · exact fun z hi hj => outside j z (List.mem_toFinset.mp hj) (co i hi)
  · exact fun z hi hj => outside i z (List.mem_toFinset.mp hi) (ia j hj)
  · exact fun z hi hj => outside i z (List.mem_toFinset.mp hi) (ob j hj)
  · exact fun z hi hj => outside i z (List.mem_toFinset.mp hi) (co j hj)
  · exact fun z hi hj => dis i j (fun eq => ne (eq ▸ rfl)) z (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)

omit [DecidableRel R] in
theorem reservedAfterRepath (L : Linker T t X) (Q : Fin (5*t) → List V)
    (head : ∀ j, (Q j).head? = (L.path j).head?) (last : ∀ j, (Q j).getLast? = (L.path j).getLast?)
    (nd : ∀ j, (Q j).Nodup) (ch : ∀ j, (Q j).IsChain R) (sub : ∀ x y, R x y → T x y)
    (outside : ∀ j z, z ∈ Q j → z ∉ L.essential) (dis : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j)
    (reserve : ∀ x y, L.owned x y → R x y) :
    let K := L.repath Q head last nd (fun i => (ch i).imp sub) outside dis
    ∀ x y, K.owned x y → R x y := by
  let K := L.repath Q head last nd (fun i => (ch i).imp sub) outside dis
  have ports : K.ports = L.ports := by
    unfold Linker.ports
    change L.essential ∪ (Finset.univ.biUnion fun j => (Q j).head?.toFinset ∪ (Q j).getLast?.toFinset) = _
    simp only [head,last]
  change ∀ x y, K.owned x y → R x y
  intro x y h
  change K.owned x y at h
  rcases h with ⟨e,⟨hx,hy⟩ | ⟨j,k,hk,rfl,rfl⟩⟩
  · exact reserve _ _ ⟨e,Or.inl ⟨ports ▸ hx,ports ▸ hy⟩⟩
  · exact List.isChain_iff_getElem.mp (ch j) k hk

omit [DecidableRel R] in
theorem ownedRestrict {s : ℕ} (L : Linker T t X)
    (a b c : Fin s ↪ Fin t) (q : Fin (5*s) ↪ Fin (5*t)) (ma : Monotone a) (mb : Monotone b) :
    let K := L.restrict a b c q ma mb
    ∀ x y, K.owned x y → L.owned x y := by
  let K := L.restrict a b c q ma mb
  have core : K.essential ⊆ L.essential := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    rcases Finset.mem_union.mp hi with hi | hi
    · rcases Finset.mem_union.mp hi with hi | hi
      · exact Finset.mem_biUnion.mpr ⟨a i,Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_union_left _ hi)⟩
      · exact Finset.mem_biUnion.mpr ⟨b i,Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_union_right _ hi)⟩
    · exact Finset.mem_biUnion.mpr ⟨c i,Finset.mem_univ _,Finset.mem_union_right _ hi⟩
  have ports : K.ports ⊆ L.ports := by
    intro z hz
    rcases Finset.mem_union.mp hz with hc | he
    · exact Finset.mem_union_left _ (core hc)
    · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q j,Finset.mem_univ _,hj⟩)
  change ∀ x y, K.owned x y → L.owned x y
  intro x y h
  refine ⟨h.1,h.2.imp (fun hp => ⟨ports hp.1,ports hp.2⟩) ?_⟩
  rintro ⟨j,hj⟩
  exact ⟨q j,hj⟩

end Thomassen.Linkers

namespace Thomassen.Repair

variable {V I : Type} {T : V → V → Prop}

theorem Spot.split {P : I → List V} (s : Spot P) :
    P s.path = (P s.path).take s.pos ++ [s.left,s.center,s.right] ++ (P s.path).drop (s.pos+3) := by
  have h := List.take_append_drop s.pos (P s.path)
  have h₀ : s.pos < (P s.path).length := by have := s.room; omega
  have h₁ : s.pos+1 < (P s.path).length := by have := s.room; omega
  rw [List.drop_eq_getElem_cons h₀,List.drop_eq_getElem_cons h₁,List.drop_eq_getElem_cons s.room] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append,Spot.left,Spot.center,Spot.right] using h.symm

/-- Replacing a segment by another with the same ends keeps a path directed. -/
theorem replaceSegment {a b p q : List V} (old : (a ++ p ++ b).IsChain T)
    (newPath : q.IsChain T) (head : q.head? = p.head?) (last : q.getLast? = p.getLast?) :
    (a ++ q ++ b).IsChain T ∧ (a ++ q ++ b).head? = (a ++ p ++ b).head? ∧
      (a ++ q ++ b).getLast? = (a ++ p ++ b).getLast? := by
  obtain ⟨left,right,cross⟩ := List.isChain_append.mp old
  obtain ⟨aPath,_,cross'⟩ := List.isChain_append.mp left
  have left' := aPath.append newPath (by simpa only [head] using cross')
  have last' : (a ++ q).getLast? = (a ++ p).getLast? := by simp only [List.getLast?_append,last]
  refine ⟨left'.append right (by simpa only [last'] using cross),?_,?_⟩
  · simp only [List.head?_append,head]
  · simp only [List.getLast?_append,last]

/-- Actual path surgery at an internal vertex. The inserted path may contain
new vertices, but may meet the old path only at the two splice endpoints. -/
theorem patchSpot {P : I → List V} (s : Spot P) (nd : (P s.path).Nodup) (ch : (P s.path).IsChain T)
    (repair : List V) (nr : repair.Nodup) (cr : repair.IsChain T)
    (head : repair.head? = some s.left) (last : repair.getLast? = some s.right)
    (isolated : ∀ z ∈ repair, z ∈ P s.path → z = s.left ∨ z = s.right) :
    ∃ q : List V, q.Nodup ∧ q.IsChain T ∧ q.head? = (P s.path).head? ∧
      q.getLast? = (P s.path).getLast? ∧ ∀ z, z ∈ q ↔ (z ∈ P s.path ∧ z ≠ s.center) ∨ z ∈ repair := by
  let a := (P s.path).take s.pos
  let b := (P s.path).drop (s.pos+3)
  let m := [s.left,s.center,s.right]
  have split : P s.path = a ++ m ++ b := s.split
  have simple : (a ++ m ++ b).Nodup := split ▸ nd
  obtain ⟨am,nb,disB⟩ := List.nodup_append.mp simple
  obtain ⟨na,nm,disA⟩ := List.nodup_append.mp am
  have avoidA {z} (hz : z ∈ a) (hr : z ∈ repair) : False := by
    have orig : z ∈ P s.path := by rw [split]; exact List.mem_append_left _ (List.mem_append_left _ hz)
    rcases isolated z hr orig with h | h <;> exact disA z hz z (by simp [m,h]) rfl
  have avoidB {z} (hz : z ∈ b) (hr : z ∈ repair) : False := by
    have orig : z ∈ P s.path := by rw [split]; exact List.mem_append_right _ hz
    rcases isolated z hr orig with h | h <;> exact disB z (List.mem_append_right _ (by simp [m,h])) z hz rfl
  obtain ⟨directed,first,final⟩ := replaceSegment (a := a) (p := m) (b := b) (split ▸ ch) cr head last
  refine ⟨a ++ repair ++ b,List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨na,nr,fun z hz w hw eq =>
    avoidA hz (eq.symm ▸ hw)⟩,nb,?_⟩,directed,first.trans (congrArg List.head? split.symm),
    final.trans (congrArg List.getLast? split.symm),?_⟩
  · intro z hz w hw eq
    subst w
    rcases List.mem_append.mp hz with ha | hr
    · exact disB z (List.mem_append_left _ ha) z hw rfl
    · exact avoidB hw hr
  · intro z
    have notA : s.center ∉ a := fun h => disA _ h _ (by simp [m]) rfl
    have notB : s.center ∉ b := fun h => disB _ (List.mem_append_right _ (by simp [m])) _ h rfl
    have hl : s.left ∈ repair := List.mem_of_head? head
    have hr : s.right ∈ repair := List.mem_of_getLast? last
    rw [split]
    simp only [List.mem_append]
    constructor
    · rintro ((ha | h) | hb)
      · exact Or.inl ⟨Or.inl (Or.inl ha),fun eq => notA (eq ▸ ha)⟩
      · exact Or.inr h
      · exact Or.inl ⟨Or.inr hb,fun eq => notB (eq ▸ hb)⟩
    · rintro (⟨(ha | hm) | hb,ne⟩ | h)
      · exact Or.inl (Or.inl ha)
      · simp only [m,List.mem_cons,List.not_mem_nil,or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inl (Or.inr hl)
        · exact (ne rfl).elim
        · exact Or.inl (Or.inr hr)
      · exact Or.inr hb
      · exact Or.inl (Or.inr h)

end Thomassen.Repair

namespace Thomassen.Repair

/-- A path slot is always read in its original coordinates. Each vertex has a
word replacing it. A change at a hole therefore leaves the coordinates of all
other holes valid, even if the replacement changes the length of the slot. -/
theorem Spot.expandAt {V I : Type} [DecidableEq V] {P : I → List V}
    (s : Spot P) (old : V → List V) (inside : List V) (nd : (P s.path).Nodup)
    (hl : old s.left = [s.left]) (hc : old s.center = [s.center])
    (hr : old s.right = [s.right]) {R : V → V → Prop}
    (ch : ((P s.path).flatMap old).IsChain R)
    (patch : (s.left :: inside ++ [s.right]).IsChain R) :
    let q := (P s.path).flatMap (Function.update old s.center inside)
    q.IsChain R ∧ q.head? = ((P s.path).flatMap old).head? ∧
      q.getLast? = ((P s.path).flatMap old).getLast? := by
  let a := (P s.path).take s.pos
  let b := (P s.path).drop (s.pos+3)
  let mid := [s.left,s.center,s.right]
  have eq : P s.path = a ++ mid ++ b := s.split
  have hn : (a ++ mid ++ b).Nodup := eq ▸ nd
  obtain ⟨am,_,db⟩ := List.nodup_append.mp hn
  obtain ⟨_,nm,da⟩ := List.nodup_append.mp am
  have cm : s.center ∈ mid := by simp [mid]
  have left : s.left ≠ s.center := fun h => (List.nodup_cons.mp nm).1 (by simp [h])
  have right : s.right ≠ s.center := by
    have h := (List.nodup_cons.mp (List.nodup_cons.mp nm).2).1
    simpa [eq_comm] using h
  have unchanged (l : List V) (h : s.center ∉ l) :
      l.flatMap (Function.update old s.center inside) = l.flatMap old := by
    simp only [List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro z hz
    exact Function.update_of_ne (fun (he : z = s.center) => h (he ▸ hz)) ..
  have aeq := unchanged a (fun h => da _ h _ cm rfl)
  have beq := unchanged b (fun h => db _ (List.mem_append_right _ cm) _ h rfl)
  rw [eq] at ch ⊢
  simp only [List.flatMap_append] at ch ⊢
  have oldMid : mid.flatMap old = mid := by simp [mid,hl,hc,hr]
  have newMid : mid.flatMap (Function.update old s.center inside) = s.left :: inside ++ [s.right] := by
    simp [mid,Function.update_of_ne left,Function.update_of_ne right,hl,hr]
  rw [aeq,beq,newMid,oldMid]
  rw [oldMid] at ch
  apply replaceSegment ch patch rfl
  exact List.getLast?_concat

theorem expandAtOther {V I : Type} [DecidableEq V] {P : I → List V}
    (s : Spot P) {j : I} (hj : j ≠ s.path) (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (g : V → List V) (inside : List V) :
    (P j).flatMap (Function.update g s.center inside) = (P j).flatMap g := by
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro z hz
  apply Function.update_of_ne
  rintro rfl
  exact dis _ _ hj _ hz (List.getElem_mem ..)

end Thomassen.Repair

namespace Thomassen.Linkers

open Thomassen.Repair

variable {V : Type} [Fintype V] [DecidableEq V] {T R : V → V → Prop}
    [DecidableRel T] [DecidableRel R] {X : Finset V} {t : ℕ}

def Linker.unitCore (L : Linker T t X) (i : Fin t) :=
  (L.indom i).vertices ∪ (L.outdom i).vertices ∪ (L.connector i).vertices

theorem Linker.mem_vertices_iff (L : Linker T t X) (z : V) :
    z ∈ L.vertices ↔ (∃ a, z ∈ L.unitCore a) ∨ ∃ b, z ∈ L.path b := by
  constructor
  · intro h
    obtain ⟨k,_,hk⟩ := Finset.mem_biUnion.mp h
    rcases k with (a | a) | (a | a)
    · exact Or.inl ⟨a,Finset.mem_union_left _ (Finset.mem_union_left _ hk)⟩
    · exact Or.inl ⟨a,Finset.mem_union_left _ (Finset.mem_union_right _ hk)⟩
    · exact Or.inl ⟨a,Finset.mem_union_right _ hk⟩
    · exact Or.inr ⟨a,List.mem_toFinset.mp hk⟩
  · rintro (⟨a,ha⟩ | ⟨a,ha⟩)
    · rcases Finset.mem_union.mp ha with h | h
      · rcases Finset.mem_union.mp h with h | h
        · exact L.indom_subset a h
        · exact L.outdom_subset a h
      · exact Finset.mem_biUnion.mpr ⟨.inr (.inl a),Finset.mem_univ _,h⟩
    · exact Finset.mem_biUnion.mpr ⟨.inr (.inr a),Finset.mem_univ _,List.mem_toFinset.mpr ha⟩

/-- Realize a duty using the specified anchors and their assigned, already
repaired through-paths. Return its interior so the two endpoints can stay in
their original slots. This works for singleton repairs and the final root. -/
theorem realizeDuty {s : ℕ} (L : Linker T t X) (sub : ∀ x y, R x y → T x y)
    (reserve : ∀ x y, L.owned x y → R x y)
    (a : Fin s ↪o Fin t) (q : Fin (5*s) ↪ Fin (5*t)) (atDuty : Fin s)
    (paths : Fin (5*s) → List V) (heads : ∀ j, (paths j).head? = (L.path (q j)).head?)
    (lasts : ∀ j, (paths j).getLast? = (L.path (q j)).getLast?)
    (nd : ∀ j, (paths j).Nodup) (ch : ∀ j, (paths j).IsChain R)
    (outside : ∀ j z, z ∈ paths j → ∀ i, z ∉ L.unitCore (a i))
    (dis : ∀ i j, i ≠ j → ∀ z ∈ paths i, z ∉ paths j)
    (d : Duty V) {x y : V}
    (ready : d.Ready R (fun _ z => ∃ u ∈ (L.indom (a atDuty)).vertices, R z u)
      (fun _ z => ∃ v ∈ (L.outdom (a atDuty)).vertices, R v z) x y)
    (dn : d.stolen.Nodup)
    (fresh : ∀ z ∈ d.stolen, (∀ i, z ∉ L.unitCore (a i)) ∧ ∀ j, z ∉ paths j) :
    ∃ inside : List V, inside.Nodup ∧ (x :: inside ++ [y]).IsChain R ∧
      ∀ z, z ∈ inside ↔ z ∈ d.stolen ∨ (∃ i, z ∈ L.unitCore (a i)) ∨ ∃ j, z ∈ paths j := by
  let K := L.restrict a.toEmbedding a.toEmbedding a.toEmbedding q a.monotone a.monotone
  have out j z (hz : z ∈ paths j) : z ∉ K.essential := by
    intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp he
    exact outside j z hz i hi
  let B := K.repath paths heads lasts nd (fun j => (ch j).imp sub) out dis
  have owned := reservedAfterRepath K paths heads lasts nd ch sub out dis
    (fun x y h => reserve x y (ownedRestrict L _ _ _ _ a.monotone a.monotone x y h))
  let A := x :: d.pre
  let C := d.post ++ [y]
  have ah : A.getLast? = some (A.getLast (by simp [A])) := List.getLast?_eq_some_getLast _
  have cz : C.head? = some (C.head (by simp [C])) := List.head?_eq_some_head _
  obtain ⟨u,hu,eu⟩ := ready.2.2.1 _ (by rw [ah]; rfl)
  obtain ⟨v,hv,ev⟩ := ready.2.2.2 _ (by rw [cz]; rfl)
  obtain ⟨p,pn,pc,ph,pt,pm⟩ := protectedHamiltonicity B owned atDuty atDuty hu hv
  have mem z : z ∈ p ↔ (∃ i, z ∈ L.unitCore (a i)) ∨ ∃ j, z ∈ paths j :=
    (pm z).trans (B.mem_vertices_iff z)
  have separate z (hz : z ∈ d.stolen) (hp : z ∈ p) : False := by
    rcases (mem z).1 hp with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact (fresh z hz).1 i hi
    · exact (fresh z hz).2 j hj
  obtain ⟨np,ns,apart⟩ := List.nodup_append.mp dn
  have np' : (d.pre ++ p).Nodup := List.nodup_append.mpr ⟨np,pn,fun z hz w hw eq =>
    separate z (List.mem_append_left _ hz) (eq.symm ▸ hw)⟩
  have c₁ : (A ++ p).IsChain R :=
    ready.1.append pc (by rw [ah,ph]; simpa using eu)
  have c₂ : ((A ++ p) ++ C).IsChain R := c₁.append ready.2.1 (by
    have ne : p ≠ [] := fun h => by simp [h] at ph
    rw [List.getLast?_append_of_ne_nil _ ne,pt,cz]
    simpa using ev)
  refine ⟨d.pre ++ p ++ d.post,List.nodup_append.mpr ⟨np',ns,?_⟩,
    by simpa only [A,C,List.cons_append,List.append_assoc] using c₂,?_⟩
  · intro z hz w hw eq
    subst w
    exact (List.mem_append.mp hz).elim (fun h => apart _ h _ hw rfl)
      (separate _ (List.mem_append_right _ hw))
  · intro z
    simp only [List.mem_append,Duty.stolen,mem]
    tauto

end Thomassen.Linkers

namespace Thomassen.Repair

/-- A repair consumes one fixed set of vertices and the current contents of
its assigned path slots. Remaining repairs may refer to other spots of the
same path. -/
structure Instructions {V I : Type} (P : I → List V) (n : ℕ) where
  spot : Fin n → Spot P
  takeSlot : Fin n → Set I
  fixed : Fin n → Set V
  exclusive : ∀ i h j, j ∈ takeSlot i → j ∈ takeSlot h → i = h
  prior : ∀ i h, i ≤ h → (spot h).path ∉ takeSlot i

namespace Instructions

variable {V I : Type} {P : I → List V} {n : ℕ} (A : Instructions P n)

def Live (k : ℕ) (j : I) := ∀ i : Fin n, i.val < k → j ∉ A.takeSlot i
def Pending (k : ℕ) (v : V) := ∃ i : Fin n, k ≤ i.val ∧ (A.spot i).center = v

abbrev Bin (I V : Type) (n : ℕ) := Fin n ⊕ I × V

def Holds (k : ℕ) (g : V → List V) : Bin I V n → V → Prop
  | .inl i, z => k ≤ i.val ∧ z ∈ A.fixed i
  | .inr (j,v), z => A.Live k j ∧ v ∈ P j ∧ ¬A.Pending k v ∧ z ∈ g v

def Single {B : Type} (f : B → V → Prop) := ∀ {b c z}, f b z → f c z → b = c

def Contents {B : Type} (f : B → V → Prop) (z : V) := ∃ b, f b z

private theorem live_step (i : Fin n) (j : I) :
    A.Live (i.val+1) j ↔ A.Live i.val j ∧ j ∉ A.takeSlot i := by
  constructor
  · exact fun h => ⟨fun a ha => h a (by omega),h i (by omega)⟩
  · rintro ⟨h,hj⟩ a ha
    by_cases eq : a = i
    · simpa [eq] using hj
    · exact h a (by have : a.val ≠ i.val := fun e => eq (Fin.ext e); omega)

private theorem pending_step (i : Fin n) (z : V) :
    A.Pending i.val z ↔ z = (A.spot i).center ∨ A.Pending (i.val+1) z := by
  constructor
  · rintro ⟨a,ha,he⟩
    by_cases eq : a = i
    · exact Or.inl (eq ▸ he.symm)
    · exact Or.inr ⟨a,by have : a.val ≠ i.val := fun e => eq (Fin.ext e); omega,he⟩
  · rintro (rfl | ⟨a,ha,he⟩)
    · exact ⟨i,le_rfl,rfl⟩
    · exact ⟨a,by omega,he⟩

private theorem take_live (i : Fin n) {j} (hj : j ∈ A.takeSlot i) : A.Live i.val j := by
  intro h lt hh
  have := A.exclusive h i j hh hj
  omega

private theorem target_live (i : Fin n) : A.Live (i.val+1) (A.spot i).path :=
  fun h lt => A.prior h i (by change h.val ≤ i.val; omega)

/-- Updating one cell of the original path template transfers exactly the
resources of this repair. The unique location of each vertex is preserved. -/
private theorem transfer [DecidableEq V] (i : Fin n) (g : V → List V) (inside : List V)
    (apart : Function.Injective fun a => (A.spot a).center)
    (slots : ∀ j h, j ≠ h → ∀ z ∈ P j, z ∉ P h)
    (mem : ∀ z, z ∈ inside ↔ z ∈ A.fixed i ∨ ∃ j ∈ A.takeSlot i, z ∈ (P j).flatMap g) :
    let before := A.Holds i.val g
    let after := A.Holds (i.val+1) (Function.update g (A.spot i).center inside)
    (Single before → Single after) ∧ ∀ z, Contents after z ↔ Contents before z := by
  classical
  let s := A.spot i
  let dst : Bin I V n := .inr (s.path,s.center)
  let move : Bin I V n → Bin I V n
    | .inl a => if a = i then dst else .inl a
    | .inr (j,v) => if j ∈ A.takeSlot i then dst else .inr (j,v)
  have contains : s.center ∈ P s.path := List.getElem_mem ..
  have pending : A.Pending i.val s.center := ⟨i,le_rfl,rfl⟩
  have done_ : ¬A.Pending (i.val+1) s.center := by
    rintro ⟨a,ha,he⟩
    have eq : a = i := apart he
    omega
  have eligible (j) (hj : j ∈ A.takeSlot i) (v) (hv : v ∈ P j) : ¬A.Pending i.val v := by
    rintro ⟨a,ha,rfl⟩
    by_cases he : j = (A.spot a).path
    · exact A.prior i a ha (he ▸ hj)
    · exact slots _ _ he _ hv (List.getElem_mem ..)
  let g' := Function.update g s.center inside
  have atDst {z} (hz : z ∈ inside) : A.Holds (i.val+1) g' dst z :=
    ⟨A.target_live i,contains,done_,by simpa [g'] using hz⟩
  have forward {b z} (h : A.Holds i.val g b z) : A.Holds (i.val+1) g' (move b) z := by
    rcases b with a | ⟨j,v⟩
    · obtain ⟨ha,hz⟩ := h
      by_cases e : a = i
      · subst a
        simpa [move] using atDst ((mem z).2 (.inl hz))
      · have lt : i.val+1 ≤ a.val := by have : a.val ≠ i.val := fun h => e (Fin.ext h); omega
        simpa [move,e,Holds] using And.intro lt hz
    · obtain ⟨live,hv,np,hz⟩ := h
      by_cases used : j ∈ A.takeSlot i
      · simpa [move,used] using atDst ((mem z).2 (.inr ⟨j,used,List.mem_flatMap.mpr ⟨v,hv,hz⟩⟩))
      · have ne : v ≠ s.center := fun he => np (he ▸ pending)
        simp only [move,if_neg used]
        exact ⟨(A.live_step i j).2 ⟨live,used⟩,hv,fun h => np ((A.pending_step i v).2 (.inr h)),
          by simpa [g',Function.update_of_ne ne] using hz⟩
  have backward {b z} (h : A.Holds (i.val+1) g' b z) :
      ∃ c, A.Holds i.val g c z ∧ move c = b := by
    rcases b with a | ⟨j,v⟩
    · obtain ⟨lt,hz⟩ := h
      have ne : a ≠ i := fun he => by subst a; omega
      exact ⟨.inl a,⟨by omega,hz⟩,by simp [move,ne]⟩
    · obtain ⟨live,hv,np,hz⟩ := h
      obtain ⟨old,unused⟩ := (A.live_step i j).1 live
      by_cases ne : v = s.center
      · subst v
        have eq : j = s.path := by by_contra e; exact slots _ _ e _ hv contains
        subst j
        have hi : z ∈ inside := by simpa [g'] using hz
        rcases (mem z).1 hi with hf | ⟨l,hl,hw⟩
        · exact ⟨.inl i,⟨le_rfl,hf⟩,by simp [move,dst]⟩
        · obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hw
          exact ⟨.inr (l,w),⟨A.take_live i hl,hw,eligible l hl w hw,hm⟩,by simp [move,hl,dst]⟩
      · exact ⟨.inr (j,v),⟨old,hv,fun hp => ((A.pending_step i v).1 hp).elim ne np,
          by simpa [g',Function.update_of_ne ne] using hz⟩,by simp [move,unused]⟩
  constructor
  · intro one b c z hb hc
    obtain ⟨p,hp,rfl⟩ := backward hb
    obtain ⟨q,hq,rfl⟩ := backward hc
    exact congrArg move (one hp hq)
  · intro z
    exact ⟨fun ⟨_,h⟩ => let ⟨c,hc,_⟩ := backward h; ⟨c,hc⟩,fun ⟨b,hb⟩ => ⟨move b,forward hb⟩⟩


variable {R : V → V → Prop}

structure GoodSlot (R : V → V → Prop) (old new_ : List V) : Prop where
  simple : new_.Nodup
  chain : new_.IsChain R
  head : new_.head? = old.head?
  last : new_.getLast? = old.getLast?

private theorem assembled (k : ℕ) (g : V → List V) (nd : ∀ v, (g v).Nodup)
    (orig : ∀ j, (P j).Nodup) (one : Single (A.Holds k g)) (j : I) (live : A.Live k j)
    (clear : ∀ v ∈ P j, ¬A.Pending k v) : ((P j).flatMap g).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => nd v,(orig j).imp_of_mem ?_⟩
  intro a b ha hb ne z za zb
  have aa : A.Holds k g (.inr (j,a)) z := ⟨live,ha,clear a ha,za⟩
  have bb : A.Holds k g (.inr (j,b)) z := ⟨live,hb,clear b hb,zb⟩
  exact ne (congrArg Prod.snd (Sum.inr.inj (one aa bb)))

private theorem locate (k : ℕ) (g : V → List V) {j z} (live : A.Live k j)
    (clear : ∀ v ∈ P j, ¬A.Pending k v) (hz : z ∈ (P j).flatMap g) :
    ∃ v, A.Holds k g (.inr (j,v)) z := by
  obtain ⟨v,hv,hm⟩ := List.mem_flatMap.mp hz
  exact ⟨v,live,hv,clear v hv,hm⟩

def Builder (R : V → V → Prop) := ∀ (i : Fin n) (Q : I → List V),
  (∀ j ∈ A.takeSlot i, GoodSlot R (P j) (Q j)) →
  (∀ j ∈ A.takeSlot i, ∀ h ∈ A.takeSlot i, j ≠ h → ∀ z ∈ Q j, z ∉ Q h) →
  (∀ j ∈ A.takeSlot i, ∀ z ∈ Q j, z ∉ A.fixed i) →
  ∃ inside : List V, inside.Nodup ∧ ((A.spot i).left :: inside ++ [(A.spot i).right]).IsChain R ∧
    ∀ z, z ∈ inside ↔ z ∈ A.fixed i ∨ ∃ j ∈ A.takeSlot i, z ∈ Q j

/-- Execute every repair in its allocated order. The output gives all surviving
slots, with their original endpoints, and an exact description of their union. -/
theorem execute [DecidableEq V]
    (nd : ∀ j, (P j).Nodup) (ch : ∀ j, (P j).IsChain R)
    (dis : ∀ j h, j ≠ h → ∀ z ∈ P j, z ∉ P h)
    (spots : ∀ i j, i ≠ j → Disjoint (A.spot i).vertices (A.spot j).vertices)
    (initial : Single (A.Holds 0 (fun v => [v]))) (build : A.Builder R) :
    ∃ Q : I → List V, (∀ j, A.Live n j → GoodSlot R (P j) (Q j)) ∧
      (∀ j h, A.Live n j → A.Live n h → j ≠ h → ∀ z ∈ Q j, z ∉ Q h) ∧
      ∀ z, (∃ j, A.Live n j ∧ z ∈ Q j) ↔ Contents (A.Holds 0 (fun v => [v])) z := by
  classical
  let init := fun v : V => [v]
  have run (k : ℕ) (le : k ≤ n) :
      ∃ g : V → List V, (∀ v, (g v).Nodup) ∧
        (∀ z, (∀ i : Fin n, i.val < k → z ≠ (A.spot i).center) → g z = [z]) ∧
        (∀ j, ((P j).flatMap g).IsChain R ∧ ((P j).flatMap g).head? = (P j).head? ∧
          ((P j).flatMap g).getLast? = (P j).getLast?) ∧ Single (A.Holds k g) ∧
        ∀ z, Contents (A.Holds k g) z ↔ Contents (A.Holds 0 init) z := by
    induction k with
    | zero =>
      exact ⟨init,by simp [init],fun _ _ => rfl,fun j => by simpa [init] using ch j,
        initial,fun _ => Iff.rfl⟩
    | succ k ih =>
      let i : Fin n := ⟨k,by omega⟩
      obtain ⟨g,gn,unchanged,paths,one,cover⟩ := ih (by omega)
      let Q j := (P j).flatMap g
      have clear (j) (hj : j ∈ A.takeSlot i) (v) (hv : v ∈ P j) : ¬ A.Pending k v := by
        rintro ⟨a,ha,rfl⟩
        by_cases e : j = (A.spot a).path
        · exact A.prior i a ha (e ▸ hj)
        · exact dis _ _ e _ hv (List.getElem_mem ..)
      have loc j (hj : j ∈ A.takeSlot i) z (hz : z ∈ Q j) :=
        A.locate k g (A.take_live i hj) (clear j hj) hz
      obtain ⟨inside,simple,chain,mem⟩ := build i Q (fun j hj => ⟨A.assembled k g gn nd one j
        (A.take_live i hj) (clear j hj),(paths j).1,(paths j).2.1,(paths j).2.2⟩) (by
          intro j hj h hh ne z hz hw
          obtain ⟨v,hv⟩ := loc j hj z hz
          obtain ⟨w,hw⟩ := loc h hh z hw
          exact ne (congrArg Prod.fst (Sum.inr.inj (one hv hw)))) (by
          intro j hj z hz h
          obtain ⟨v,hv⟩ := loc j hj z hz
          have hf : A.Holds k g (.inl i) z := ⟨le_rfl,h⟩
          cases one hf hv)
      let s := A.spot i
      have inert (v) (hv : v ∈ s.vertices) : g v = [v] := unchanged v (by
        intro a ha e
        have ne : i ≠ a := fun eq => by change a.val < i.val at ha; subst a; omega
        exact Finset.disjoint_left.mp (spots i a ne) hv (by simp [e,Spot.vertices]))
      have inj : Function.Injective fun a => (A.spot a).center := by
        intro a b e
        change (A.spot a).center = (A.spot b).center at e
        by_contra ne
        exact Finset.disjoint_left.mp (spots a b ne) (show (A.spot a).center ∈ _ by simp [Spot.vertices])
          (by rw [e]; simp [Spot.vertices])
      let g' := Function.update g s.center inside
      obtain ⟨newSingle,newCover⟩ := A.transfer i g inside inj dis mem
      refine ⟨g',fun v => ?_,fun v h => ?_,fun j => ?_,newSingle one,fun z => (newCover z).trans (cover z)⟩
      · by_cases e : v = s.center
        · simpa [g',e] using simple
        · simpa [g',Function.update_of_ne e] using gn v
      · have ne : v ≠ s.center := h i (by dsimp [i]; omega)
        simpa [g',Function.update_of_ne ne] using unchanged v (fun a ha => h a (by omega))
      · by_cases e : j = s.path
        · subst j
          obtain ⟨c,h,l⟩ := s.expandAt g inside (nd _) (inert _ (by simp [Spot.vertices]))
            (inert _ (by simp [Spot.vertices])) (inert _ (by simp [Spot.vertices])) (paths _).1 chain
          exact ⟨c,h.trans (paths _).2.1,l.trans (paths _).2.2⟩
        · simpa only [g',expandAtOther s e dis g inside] using paths j
  obtain ⟨g,gn,_,paths,one,cover⟩ := run n le_rfl
  have clear (v : V) : ¬ A.Pending n v := fun ⟨a,h,_⟩ => (Nat.not_le_of_lt a.isLt) h
  have loc j (hj : A.Live n j) z (hz : z ∈ (P j).flatMap g) := A.locate n g hj (fun v _ => clear v) hz
  refine ⟨fun j => (P j).flatMap g,fun j hj => ⟨A.assembled n g gn nd one j hj (fun v _ => clear v),
    (paths j).1,(paths j).2.1,(paths j).2.2⟩,?_,?_⟩
  · intro j h hj hh ne z hz hw
    obtain ⟨v,hv⟩ := loc j hj z hz
    obtain ⟨w,hw⟩ := loc h hh z hw
    exact ne (congrArg Prod.fst (Sum.inr.inj (one hv hw)))
  · intro z
    apply Iff.trans _ (cover z)
    constructor
    · rintro ⟨j,hj,hz⟩
      obtain ⟨v,hv⟩ := loc j hj z hz
      exact ⟨_,hv⟩
    · rintro ⟨a,h⟩
      rcases a with i | ⟨j,v⟩
      · exact ((Nat.not_le_of_lt i.isLt) h.1).elim
      · exact ⟨j,h.1,List.mem_flatMap.mpr ⟨v,h.2.1,h.2.2.2⟩⟩

end Instructions
end Thomassen.Repair

namespace Thomassen.Linkers

open Thomassen.Repair
open Thomassen.Repair.Instructions

variable {V J : Type} [Fintype V] [DecidableEq V] {T R : V → V → Prop}
    [DecidableRel T] [DecidableRel R] {X : Finset V}

private def Support (L : Linker T 16 X) (d : Duty V) (B : Finset (Fin 16)) : Set V :=
  {z | z ∈ d.stolen ∨ ∃ i ∈ B, z ∈ L.unitCore i}

private theorem dutyOnSets (L : Linker T 16 X) (sub : ∀ x y, R x y → T x y)
    (reserve : ∀ x y, L.owned x y → R x y) (B : Finset (Fin 16)) (C : Finset (Fin 80))
    (size : C.card = 5*B.card) (a : Fin 16) (ha : a ∈ B) (d : Duty V) {x y : V}
    (ready : d.Ready R (fun _ z => ∃ u ∈ (L.indom a).vertices, R z u)
      (fun _ z => ∃ v ∈ (L.outdom a).vertices, R v z) x y)
    (dn : d.stolen.Nodup) (apart : ∀ z ∈ d.stolen, ∀ i ∈ B, z ∉ L.unitCore i)
    (original paths : Fin 80 → List V)
    (head : ∀ j, (original j).head? = (L.path j).head?)
    (last : ∀ j, (original j).getLast? = (L.path j).getLast?)
    (good : ∀ j ∈ C, GoodSlot R (original j) (paths j))
    (dis : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ∀ z ∈ paths i, z ∉ paths j)
    (out : ∀ j ∈ C, ∀ z ∈ paths j, z ∉ Support L d B) :
    ∃ inside : List V, inside.Nodup ∧ (x :: inside ++ [y]).IsChain R ∧
      ∀ z, z ∈ inside ↔ z ∈ Support L d B ∨ ∃ j ∈ C, z ∈ paths j := by
  let e := B.orderEmbOfFin rfl
  let q := C.orderEmbOfFin size
  have eb : Set.range e = (B : Set _) := B.range_orderEmbOfFin rfl
  have qc : Set.range q = (C : Set _) := C.range_orderEmbOfFin size
  obtain ⟨u,hu⟩ : a ∈ Set.range e := eb.symm ▸ ha
  have em i : e i ∈ B := B.orderEmbOfFin_mem rfl i
  have qm j : q j ∈ C := C.orderEmbOfFin_mem size j
  obtain ⟨p,pn,pc,pm⟩ := realizeDuty L sub reserve e q.toEmbedding u (fun j => paths (q j))
    (fun j => (good _ (qm j)).head.trans (head _)) (fun j => (good _ (qm j)).last.trans (last _))
    (fun j => (good _ (qm j)).simple) (fun j => (good _ (qm j)).chain)
    (fun j z hz i hi => out _ (qm j) z hz (.inr ⟨_,em i,hi⟩))
    (fun i j ne => dis _ (qm i) _ (qm j) (q.injective.ne ne)) d (hu.symm ▸ ready) dn
    (fun z hz => ⟨fun i => apart _ hz _ (em i),fun j hj => out _ (qm j) _ hj (.inl hz)⟩)
  refine ⟨p,pn,pc,fun z => (pm z).trans ?_⟩
  change (_ ∨ (∃ i, z ∈ L.unitCore (e i)) ∨ ∃ j, z ∈ paths (q j)) ↔
    (_ ∨ ∃ i ∈ B, z ∈ L.unitCore i) ∨ ∃ j ∈ C, z ∈ paths j
  constructor
  · rintro (h | ⟨i,h⟩ | ⟨j,h⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨_,em i,h⟩)
    · exact .inr ⟨_,qm j,h⟩
  · rintro ((h | ⟨i,hi,h⟩) | ⟨j,hj,h⟩)
    · exact .inl h
    · obtain ⟨i,rfl⟩ : i ∈ Set.range e := eb.symm ▸ hi
      exact .inr (.inl ⟨_,h⟩)
    · obtain ⟨j,rfl⟩ : j ∈ Set.range q := qc.symm ▸ hj
      exact .inr (.inr ⟨_,h⟩)

theorem Linker.unitCore_exception {t} (L : Linker T t X) (i : Fin t) : L.unitCore i ⊆ X :=
  Finset.union_subset (Finset.union_subset (L.inException i).2 (L.outException i).2) (L.connectorException i)

theorem Linker.core_separate {t} (L : Linker T t X) {i j : Fin t} (ne : i ≠ j) :
    Disjoint (L.unitCore i) (L.unitCore j) := by
  simp only [Linker.unitCore,Finset.disjoint_union_left,Finset.disjoint_union_right]
  repeat' constructor
  all_goals first
    | exact L.disjoint (.inl (.inl i)) (.inl (.inl j)) (by simpa using ne)
    | exact L.disjoint (.inl (.inl i)) (.inl (.inr j)) (by simp)
    | exact L.disjoint (.inl (.inl i)) (.inr (.inl j)) (by simp)
    | exact L.disjoint (.inl (.inr i)) (.inl (.inl j)) (by simp)
    | exact L.disjoint (.inl (.inr i)) (.inl (.inr j)) (by simpa using ne)
    | exact L.disjoint (.inl (.inr i)) (.inr (.inl j)) (by simp)
    | exact L.disjoint (.inr (.inl i)) (.inl (.inl j)) (by simp)
    | exact L.disjoint (.inr (.inl i)) (.inl (.inr j)) (by simp)
    | exact L.disjoint (.inr (.inl i)) (.inr (.inl j)) (by simpa using ne)

/-- Reroute all external slots and return just the interior of the new link.
This permits the terminals to stay at the ends of existing paths. -/
def InteriorResult (R : V → V → Prop) (P : J ⊕ Fin 80 → List V) (core : Set V) (x y : V) : Prop :=
  ∃ (inside : List V) (updated : J → List V), inside.Nodup ∧ (x :: inside ++ [y]).IsChain R ∧
    (∀ j, GoodSlot R (P (.inl j)) (updated j)) ∧
    (∀ j h, j ≠ h → ∀ z ∈ updated j, z ∉ updated h) ∧
    (∀ j z, z ∈ updated j → z ∉ inside) ∧
    ∀ z, (z ∈ inside ∨ ∃ j, z ∈ updated j) ↔ z ∈ core ∨ ∃ j, z ∈ P j

theorem executeForward (L : Linker T 16 X) (sub : ∀ x y, R x y → T x y)
    (reserve : ∀ x y, L.owned x y → R x y) (P : J ⊕ Fin 80 → List V)
    (head : ∀ j, (P (.inr j)).head? = (L.path j).head?)
    (last : ∀ j, (P (.inr j)).getLast? = (L.path j).getLast?)
    (nd : ∀ j, (P j).Nodup) (ch : ∀ j, (P j).IsChain R)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (out : ∀ j z, z ∈ P j → z ∉ L.essential) (F : Finset V)
    (protect : L.essential ⊆ F) (cover : ∀ z, z ∉ F → ∃ j, z ∈ P j)
    (x y : V) (plan : ReadyRepairs L R P F x y) :
    InteriorResult R P L.essential x y := by
  classical
  obtain ⟨W,S,_,fresh,cert,U,root,alloc,separate,size,full⟩ := plan
  let n := S.fixes.length
  let f (i : Fin n) := S.fixes.get i
  let d : Fin (n+1) → Duty V := Fin.cases S.main (fun i => (f i).2)
  let ds := S.main :: S.fixes.map Prod.snd
  have dl : List.ofFn d = ds := by
    rw [List.ofFn_succ]
    simp only [d,Fin.cases_zero,Fin.cases_succ,ds,List.cons.injEq,true_and,f,List.get_eq_getElem]
    exact List.ofFn_getElem_eq_map _ _
  have dm t : d t ∈ ds := dl ▸ List.mem_ofFn.mpr ⟨t,rfl⟩
  have flat : ds.flatMap Duty.stolen = S.stolen := by simp [ds,Schedule.stolen,List.flatMap_map]
  have af : ds.map Duty.anchor = S.anchors := by simp [ds,Schedule.anchors,List.map_map,Function.comp_def]
  have stolenN := List.nodup_flatMap.mp (flat.symm ▸ cert.distinctStolen)
  have dn i : (d i).stolen.Nodup := stolenN.1 _ (dm i)
  have sf i z (hz : z ∈ (d i).stolen) : z ∈ W :=
    cert.stolenIn z (flat ▸ List.mem_flatMap.mpr ⟨_,dm i,hz⟩)
  have unCore {i z} (hz : z ∈ (d i).stolen) : z ∉ L.essential := fun h =>
    Finset.disjoint_left.mp fresh (sf _ _ hz) (protect h)
  have contain (i : Fin 16) {z} (hz : z ∈ L.unitCore i) : z ∈ L.essential :=
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hz⟩
  have anchored i : (d i).anchor ∈ S.anchors := af ▸ List.mem_map.mpr ⟨_,dm i,rfl⟩
  have small i : (d i).anchor < 16 := (cert.bounds _ (anchored i)).2
  let a (i) : Fin 16 := ⟨(d i).anchor,small i⟩
  have anchors : List.ofFn (fun i => (d i).anchor) = S.anchors := by
    change List.ofFn (Duty.anchor ∘ d) = _
    rw [← List.map_ofFn,dl,af]
  have ai : Function.Injective a := by
    have h := List.nodup_ofFn.mp (anchors.symm ▸ cert.distinctAnchors)
    exact fun _ _ eq => h (congrArg Fin.val eq)
  have pair : ∀ i j, i ≠ j → ∀ z ∈ (d i).stolen, z ∉ (d j).stolen := by
    have ds' := stolenN.2
    rw [← dl,List.pairwise_ofFn] at ds'
    intro i j ne z hi hj
    rcases lt_or_gt_of_ne ne with h | h
    · exact ds' h hi hj
    · exact ds' h hj hi
  let rest := Finset.univ \ Finset.univ.image (fun i : Fin n => a i.succ)
  have rm b : b ∈ rest ↔ ∀ i : Fin n, a i.succ ≠ b := by simp [rest]
  have restN : rest.card = 16-n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ (show Function.Injective (fun i : Fin n => a i.succ) from ai.comp (Fin.succ_injective _))]
    simp
  have mainIn : a 0 ∈ rest := (rm _).2 fun i => ai.ne (Fin.succ_ne_zero i)
  let units : Fin (n+1) → Finset (Fin 16) := Fin.cases rest (fun i => {a i.succ})
  have partitionUnits (b : Fin 16) : ∃ i, b ∈ units i := by
    by_cases h : b ∈ rest
    · exact ⟨0,h⟩
    · obtain ⟨i,he⟩ := Classical.not_forall.mp (fun p => h ((rm b).2 p))
      exact ⟨i.succ,Finset.mem_singleton.mpr (not_ne_iff.mp he).symm⟩
  have unitUnique (i j : Fin (n+1)) (b : Fin 16) (h : b ∈ units i) (h' : b ∈ units j) : i = j := by
    revert h h'
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · exact fun h h' => False.elim ((rm _).1 h j (Finset.mem_singleton.mp h').symm)
    · exact fun h h' => False.elim ((rm _).1 h' i (Finset.mem_singleton.mp h).symm)
    · exact fun h h' => ai ((Finset.mem_singleton.mp h).symm.trans (Finset.mem_singleton.mp h'))
  let B i := Support L (d i) (units i)
  have uniqueB {i j z} (h : z ∈ B i) (h' : z ∈ B j) : i = j := by
    by_contra ne
    rcases h with h | ⟨u,hu,h⟩ <;> rcases h' with h' | ⟨v,hv,h'⟩
    · exact pair i j ne z h h'
    · exact unCore h (contain _ h')
    · exact unCore h' (contain _ h)
    · by_cases e : u = v
      · exact ne (unitUnique i j u hu (e ▸ hv))
      · exact Finset.disjoint_left.mp (L.core_separate e) h h'
  let A : Instructions P n := {
    spot := fun i => (f i).1
    takeSlot := fun i => {j | ∃ p ∈ U i, j = Sum.inr p}
    fixed := fun i => B i.succ
    exclusive := by
      rintro i j _ ⟨p,hp,rfl⟩ ⟨p',hp',h⟩
      cases Sum.inr.inj h
      by_contra ne
      exact Finset.disjoint_left.mp (separate i j ne) hp hp'
    prior := by rintro i j le ⟨p,hp,eq⟩; exact (alloc i).2.2 j le p hp eq }
  have spotDis (i j : Fin n) (ne : i ≠ j) : Disjoint (A.spot i).vertices (A.spot j).vertices := by
    have h {i j : Fin n} (lt : i < j) := List.pairwise_iff_getElem.mp cert.disjointHoles i.val j.val i.isLt j.isLt lt
    exact (lt_or_gt_of_ne ne).elim (fun lt => h lt) (fun lt => (h lt).symm)
  have pending {j z} (hz : z ∈ P j) : A.Pending 0 z ↔ z ∈ S.stolen := by
    rw [cert.exactlyRemoved j z hz]
    constructor
    · rintro ⟨i,_,hi⟩
      exact ⟨_,List.get_mem ..,hi⟩
    · rintro ⟨v,hv,he⟩
      obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hv
      exact ⟨⟨k,hk⟩,Nat.zero_le _,he⟩
  have notB {j z} (hz : z ∈ P j) (np : ¬A.Pending 0 z) i : z ∉ B i := by
    rintro (hs | ⟨a,_,h⟩)
    · exact np ((pending hz).2 (flat ▸ List.mem_flatMap.mpr ⟨_,dm i,hs⟩))
    · exact out j z hz (contain a h)
  have initial : Single (A.Holds 0 (fun z => [z])) := by
    intro b c z hb hc
    rcases b with i | ⟨j,v⟩ <;> rcases c with h | ⟨l,w⟩
    · exact congrArg Sum.inl (Fin.succ_injective _ (uniqueB hb.2 hc.2))
    · obtain ⟨_,hw,np,hh⟩ := hc
      exact (notB hw np i.succ (List.mem_singleton.mp hh ▸ hb.2)).elim
    · obtain ⟨_,hv,np,hh⟩ := hb
      exact (notB hv np h.succ (List.mem_singleton.mp hh ▸ hc.2)).elim
    · obtain ⟨_,hv,_,hz⟩ := hb
      obtain ⟨_,hw,_,hx⟩ := hc
      obtain rfl := List.mem_singleton.mp hz
      obtain rfl := List.mem_singleton.mp hx
      by_cases e : j = l
      · simp [e]
      · exact (dis _ _ e _ hv hw).elim
  let idx (m : ℕ) : Fin 16 := ⟨min m 15,by omega⟩
  have idxA i : idx (d i).anchor = a i := Fin.ext (Nat.min_eq_left (by have := small i; omega))
  have rdy i {u v} (h : (d i).Ready R (fun n z => ∃ w ∈ (L.indom (idx n)).vertices, R z w)
      (fun n z => ∃ w ∈ (L.outdom (idx n)).vertices, R w z) u v) :
      (d i).Ready R (fun _ z => ∃ w ∈ (L.indom (a i)).vertices, R z w)
        (fun _ z => ∃ w ∈ (L.outdom (a i)).vertices, R w z) u v := by
    simpa only [Duty.Ready,idxA] using h
  have build : A.Builder R := by
    intro i Q good qdis qout
    have take (p) (hp : p ∈ U i) : Sum.inr p ∈ A.takeSlot i := ⟨p,hp,rfl⟩
    obtain ⟨q,qn,qc,qm⟩ := dutyOnSets L sub reserve (units i.succ) (U i)
      (by simpa [units] using (alloc i).1) (a i.succ) (Finset.mem_singleton_self _) (d i.succ)
      (rdy i.succ (cert.repairsReady (f i) (List.get_mem ..))) (dn _)
      (fun _ hz b _ hb => unCore hz (contain b hb)) (fun p => P (.inr p)) (fun p => Q (.inr p))
      head last (fun p hp => good _ (take _ hp))
      (fun p hp b hb ne => qdis _ (take _ hp) _ (take _ hb) (Sum.inr_injective.ne ne))
      (fun p hp => qout _ (take _ hp))
    refine ⟨q,qn,qc,fun z => (qm z).trans (or_congr_right ?_)⟩
    exact ⟨fun ⟨p,hp,h⟩ => ⟨_,take p hp,h⟩,fun ⟨_,⟨p,hp,rfl⟩,h⟩ => ⟨p,hp,h⟩⟩
  obtain ⟨Q,good,qdis,inventory⟩ := A.execute nd ch dis spotDis initial build
  have liveL (j : J) : A.Live n (.inl j) := by rintro i _ ⟨p,_,e⟩; cases e
  have liveR (p : Fin 80) : A.Live n (.inr p) ↔ p ∈ root := by
    constructor
    · intro live
      have h : p ∈ root ∪ Finset.univ.biUnion U := full.symm ▸ Finset.mem_univ p
      rcases Finset.mem_union.mp h with h | h
      · exact h
      · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
        exact (live i i.isLt ⟨p,hi,rfl⟩).elim
    · rintro hp i _ ⟨q,hq,e⟩
      cases Sum.inr.inj e
      exact Finset.disjoint_left.mp (alloc i).2.1 hq hp
  have notRoot {j z} (hj : A.Live n j) (hz : z ∈ Q j) : z ∉ B 0 := by
    obtain ⟨b,h⟩ := (inventory z).1 ⟨j,hj,hz⟩
    rcases b with i | ⟨l,w⟩
    · exact fun hm => Fin.succ_ne_zero i (uniqueB h.2 hm)
    · obtain ⟨_,hw,np,hh⟩ := h
      obtain rfl := List.mem_singleton.mp hh
      exact notB hw np _
  obtain ⟨inside,simple,chain,mainMem⟩ := dutyOnSets L sub reserve rest root
    (restN.symm ▸ size) (a 0) mainIn (d 0) (rdy 0 cert.mainReady) (dn _)
    (fun _ hz b _ hb => unCore hz (contain b hb)) (fun p => P (.inr p)) (fun p => Q (.inr p))
    head last (fun p hp => good _ ((liveR p).2 hp))
    (fun p hp b hb ne => qdis _ _ ((liveR p).2 hp) ((liveR b).2 hb) (Sum.inr_injective.ne ne))
    (fun p hp z hz => notRoot ((liveR p).2 hp) hz)
  have all z : (z ∈ B 0 ∨ Contents (A.Holds 0 (fun v => [v])) z) ↔
      z ∈ L.essential ∨ ∃ j, z ∈ P j := by
    have fromB i (h : z ∈ B i) : z ∈ L.essential ∨ ∃ j, z ∈ P j := by
      rcases h with h | ⟨b,_,h⟩
      · exact .inr (cover z (Finset.disjoint_left.mp fresh (sf i z h)))
      · exact .inl (contain b h)
    have toB i (h : z ∈ B i) : z ∈ B 0 ∨ Contents (A.Holds 0 (fun v => [v])) z := by
      revert h
      exact Fin.cases Or.inl (fun j hj => Or.inr ⟨.inl j,Nat.zero_le _,hj⟩) i
    constructor
    · rintro (h | ⟨b,h⟩)
      · exact fromB 0 h
      · rcases b with i | ⟨j,v⟩
        · exact fromB _ h.2
        · exact .inr ⟨j,(List.mem_singleton.mp h.2.2.2).symm ▸ h.2.1⟩
    · rintro (he | ⟨j,hj⟩)
      · obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp he
        obtain ⟨i,hi⟩ := partitionUnits b
        exact toB i (.inr ⟨b,hi,hb⟩)
      · by_cases h : A.Pending 0 z
        · obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp (flat.symm ▸ (pending hj).1 h)
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (dl.symm ▸ hu)
          exact toB i (.inl hz)
        · exact .inr ⟨.inr (j,z),fun _ h => by omega,hj,h,by simp⟩
  refine ⟨inside,fun j => Q (.inl j),simple,chain,fun j => good _ (liveL j),
    fun i j ne => qdis _ _ (liveL i) (liveL j) (Sum.inl_injective.ne ne),?_,?_⟩
  · intro j z hz hm
    rcases (mainMem z).1 hm with hb | ⟨p,hp,hs⟩
    · exact notRoot (liveL _) hz hb
    · exact qdis _ _ (liveL j) ((liveR p).2 hp) (by simp) _ hz hs
  · intro z
    change (_ ∨ _) ↔ z ∈ L.essential ∨ ∃ j, z ∈ P j
    rw [mainMem,← all,← inventory]
    constructor
    · rintro ((h | ⟨p,hp,hs⟩) | ⟨j,hj⟩)
      · exact .inl h
      · exact .inr ⟨_,(liveR p).2 hp,hs⟩
      · exact .inr ⟨_,liveL j,hj⟩
    · rintro (h | ⟨j,hj,h⟩)
      · exact .inl (.inl h)
      · rcases j with j | p
        · exact .inr ⟨j,h⟩
        · exact .inl (.inr ⟨p,(liveR p).1 hj,h⟩)

end Thomassen.Linkers

namespace Thomassen.Linkers

open Thomassen.Repair.Instructions

variable {V J : Type} [Fintype V] [DecidableEq V] {T R : V → V → Prop}
    [DecidableRel T] [DecidableRel R] {X : Finset V} {t : ℕ}

theorem Linker.essential_reverse (L : Linker T t X) : L.reverse.essential = L.essential := by
  have cv i : (L.reverse.connector i).vertices = (L.connector i).vertices := by
    ext z
    change z ∈ ((L.connector i).five.map List.reverse).flatten.toFinset ↔ _
    simp [Connector.vertices]
    constructor
    · rintro ⟨p,hp,hz⟩
      exact ⟨p.reverse,hp,List.mem_reverse.mpr hz⟩
    · rintro ⟨p,hp,hz⟩
      exact ⟨p.reverse,by simpa using hp,List.mem_reverse.mpr hz⟩
  ext z
  simp only [Linker.essential,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_union,cv]
  change (∃ i, (z ∈ (L.outdom i).vertices ∨ z ∈ (L.indom i).vertices) ∨ _) ↔ _
  exact exists_congr fun i => or_congr_left or_comm

omit [DecidableRel R] in
theorem Linker.through_chain (L : Linker T t X) (reserve : ∀ x y, L.owned x y → R x y) (j) :
    (L.path j).IsChain R := List.isChain_iff_getElem.mpr fun k hk =>
  reserve _ _ ⟨List.isChain_iff_getElem.mp (L.through j).2.2 k hk, Or.inr ⟨j,k,hk,rfl,rfl⟩⟩

omit [DecidableRel R] in
private theorem reserveReverse (L : Linker T t X) (reserve : ∀ x y, L.owned x y → R x y) :
    ∀ x y, L.reverse.owned x y → R y x := by
  have port : L.reverse.ports = L.ports := by
    simp only [Linker.ports,L.essential_reverse]
    congr 1
    apply congrArg (Finset.univ.biUnion)
    funext j
    change (L.path j).reverse.head?.toFinset ∪ (L.path j).reverse.getLast?.toFinset = _
    simp [Finset.union_comm]
  intro x y h
  rcases h with ⟨e,⟨hx,hy⟩ | ⟨j,k,hk,rfl,rfl⟩⟩
  · exact reserve _ _ ⟨e,.inl ⟨port ▸ hy,port ▸ hx⟩⟩
  · exact List.isChain_iff_getElem.mp (List.isChain_reverse.mpr (L.through_chain reserve j) :
      (L.path j).reverse.IsChain (fun u v => R v u)) k hk

theorem routeInterior [Fintype J] (L : Linker T 16 X)
    (hl : ∀ x, ¬T x x) (ht : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) (sub : ∀ x y, R x y → T x y)
    {d : ℕ} (missing : ∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (reserve : ∀ x y, L.owned x y → R x y) (P : J ⊕ Fin 80 → List V)
    (head : ∀ j, (P (.inr j)).head? = (L.path j).head?)
    (last : ∀ j, (P (.inr j)).getLast? = (L.path j).getLast?)
    (nd : ∀ j, (P j).Nodup) (ch : ∀ j, (P j).IsChain R)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j)
    (out : ∀ j z, z ∈ P j → z ∉ L.essential) (F : Finset V)
    (protect : L.essential ⊆ F) (cover : ∀ z, z ∉ F → ∃ j, z ∈ P j)
    (x y : V) (s : ℕ) (large : 2*(3*(F.card+45)+3*(X.card+512*d)+2*Fintype.card (J ⊕ Fin 80)+d+1) ≤ s)
    (deg : ∀ v, s ≤ (Finset.univ.filter (T v)).card ∧ s ≤ (Finset.univ.filter (fun w => T w v)).card) :
    InteriorResult R P L.essential x y := by
  rcases scheduleEitherDirection L hl ht sub missing P nd dis F x y s large deg with h | h
  · exact executeForward L sub reserve P head last nd ch dis out F protect cover x y h
  · let P' j := (P j).reverse
    obtain ⟨p,U,pn,pc,good,ud,apart,mem⟩ := executeForward L.reverse (fun u v => sub v u)
      (reserveReverse L reserve) P'
      (fun j => by change (P _).reverse.head? = (L.path j).reverse.head?; simpa using last j)
      (fun j => by change (P _).reverse.getLast? = (L.path j).reverse.getLast?; simpa using head j)
      (fun j => by simpa [P'] using nd j) (fun j => List.isChain_reverse.mpr (ch j))
      (fun i j ne z hi hj => dis _ _ ne z (List.mem_reverse.mp hi) (List.mem_reverse.mp hj))
      (fun j z hz => by rw [L.essential_reverse]; exact out _ _ (List.mem_reverse.mp hz))
      F (L.essential_reverse.symm ▸ protect) (fun z hz => by simpa [P'] using cover z hz) y x h
    refine ⟨p.reverse,fun j => (U j).reverse,by simpa using pn,?_,fun j => ?_,?_,?_,?_⟩
    · simpa [List.reverse_append] using (List.isChain_reverse.mpr pc :
        (y :: p ++ [x]).reverse.IsChain R)
    · have g := good j
      exact ⟨by simpa using g.simple,List.isChain_reverse.mpr g.chain,
        by simpa [P'] using g.last,by simpa [P'] using g.head⟩
    · exact fun i j ne z hi hj => ud i j ne z (List.mem_reverse.mp hi) (List.mem_reverse.mp hj)
    · exact fun j z hz hp => apart j z (List.mem_reverse.mp hz) (List.mem_reverse.mp hp)
    · intro z
      simpa [P',L.essential_reverse] using mem z

end Thomassen.Linkers

namespace Thomassen.Linkers

open Thomassen.Repair.Instructions

structure PathFamily {I V : Type} (R : V → V → Prop) (P : I → List V) : Prop where
  simple : ∀ i, (P i).Nodup
  chain : ∀ i, (P i).IsChain R
  disjoint : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j

private theorem goodEmpty {V : Type} {R : V → V → Prop} {q : List V} (g : GoodSlot R [] q) :
    q = [] := List.head?_eq_none_iff.mp g.head

/-- Consume the linker whose through paths occupy the slots e. Put the new
link interior in the empty slot b. All other slots retain their endpoints. -/
theorem consumeLinker {V I : Type} [Fintype V] [Fintype I] [DecidableEq V]
    {T R : V → V → Prop} [DecidableRel T] [DecidableRel R] {X : Finset V}
    (L : Linker T 16 X)
    (hl : ∀ x, ¬T x x) (ht : ∀ x y, x ≠ y → (T x y ↔ ¬T y x)) (sub : ∀ x y, R x y → T x y)
    {d : ℕ} (missing : ∀ v, ∃ S : Finset V, S.card ≤ d ∧ ∀ w, w ≠ v → w ∉ S → R v w ∨ R w v)
    (reserve : ∀ x y, L.owned x y → R x y) (P : I → List V) (hP : PathFamily R P)
    (e : Fin 80 ↪ I) (b : I) (free : P b = []) (diff : ∀ j, b ≠ e j)
    (head : ∀ j, (P (e j)).head? = (L.path j).head?)
    (last : ∀ j, (P (e j)).getLast? = (L.path j).getLast?)
    (out : ∀ j z, z ∈ P j → z ∉ L.essential) (cover : ∀ z, z ∉ X → ∃ j, z ∈ P j)
    (x y : V) (s : ℕ) (large : 2*(3*(X.card+45)+3*(X.card+512*d)+2*Fintype.card (I ⊕ Fin 80)+d+1) ≤ s)
    (deg : ∀ v, s ≤ (Finset.univ.filter (T v)).card ∧ s ≤ (Finset.univ.filter (fun w => T w v)).card) :
    ∃ U : I → List V, PathFamily R U ∧
      (∀ z, (∃ i, z ∈ U i) ↔ z ∈ L.essential ∨ ∃ i, z ∈ P i) ∧
      (x :: U b ++ [y]).IsChain R ∧ (∀ j, U (e j) = []) ∧
      ∀ j, j ≠ b → j ∉ Set.range e → GoodSlot R (P j) (U j) := by
  classical
  let mask j := if j ∈ Set.range e then [] else P j
  let Q : I ⊕ Fin 80 → List V := Sum.elim mask (fun j => P (e j))
  have keep j (h : j ∉ Set.range e) : Q (.inl j) = P j := if_neg h
  have drop_ j (h : j ∈ Set.range e) : Q (.inl j) = [] := if_pos h
  have picked j : e j ∈ Set.range e := ⟨j,rfl⟩
  have include_ {i z} (hz : z ∈ mask i) : i ∉ Set.range e ∧ z ∈ P i := by
    by_cases h : i ∈ Set.range e <;> simp_all [mask]
  have oldMem z : (∃ j, z ∈ Q j) ↔ ∃ i, z ∈ P i := by
    constructor
    · rintro ⟨j,hj⟩
      rcases j with j | j
      · exact ⟨_,(include_ hj).2⟩
      · exact ⟨_,hj⟩
    · rintro ⟨j,hj⟩
      by_cases h : j ∈ Set.range e
      · obtain ⟨p,rfl⟩ := h; exact ⟨.inr p,hj⟩
      · exact ⟨.inl j,(keep j h).symm ▸ hj⟩
  have nd : ∀ j, (Q j).Nodup := by
    rintro (j | j)
    · by_cases h : j ∈ Set.range e
      · rw [drop_ j h]; simp
      · rw [keep j h]; exact hP.simple _
    · exact hP.simple _
  have ch : ∀ j, (Q j).IsChain R := by
    rintro (j | j)
    · by_cases h : j ∈ Set.range e
      · rw [drop_ j h]; simp
      · rw [keep j h]; exact hP.chain _
    · exact hP.chain _
  have dis : ∀ i j, i ≠ j → ∀ z ∈ Q i, z ∉ Q j := by
    rintro (i | i) (j | j) ne z hi hj
    · exact hP.disjoint i j (fun eq => ne (eq ▸ rfl)) z (include_ hi).2 (include_ hj).2
    · exact hP.disjoint i _ (fun eq => (include_ hi).1 ⟨j,eq.symm⟩) z (include_ hi).2 hj
    · exact hP.disjoint _ j (fun eq => (include_ hj).1 ⟨i,eq⟩) z hi (include_ hj).2
    · exact hP.disjoint _ _ (e.injective.ne (fun (eq : i = j) => ne (eq ▸ rfl))) z hi hj
  have prot : L.essential ⊆ X := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    exact L.unitCore_exception i hi
  obtain ⟨p,A,pn,pc,good,apart,pa,mem⟩ := routeInterior L hl ht sub missing reserve Q head last nd ch dis
    (fun j z hz hc => by obtain ⟨a,ha⟩ := (oldMem z).1 ⟨j,hz⟩; exact out a z ha hc)
    X prot (fun z hz => (oldMem z).2 (cover z hz)) x y s large deg
  have mb : Q (.inl b) = [] := by simp [Q,mask,free]
  have ab : A b = [] := goodEmpty (mb ▸ good b)
  let U := Function.update A b p
  have box : U b = p := Function.update_self ..
  have other (j) (h : j ≠ b) : U j = A j := Function.update_of_ne h ..
  refine ⟨U,⟨fun j => ?_,fun j => ?_,?_⟩,?_,by rwa [box],?_,?_⟩
  · by_cases h : j = b
    · simpa [h,box] using pn
    · simpa [other j h] using (good j).simple
  · by_cases h : j = b
    · rw [h,box]
      exact (List.isChain_append.mp (List.isChain_cons.mp pc).2).1
    · simpa [other j h] using (good j).chain
  · intro i j ne z hi hj
    by_cases ib : i = b
    · subst i
      exact pa j z (other j ne.symm ▸ hj) (box ▸ hi)
    · by_cases jb : j = b
      · subst j; exact pa i z (other i ib ▸ hi) (box ▸ hj)
      · exact apart i j ne z (other i ib ▸ hi) (other j jb ▸ hj)
  · intro z
    have eq : (∃ j, z ∈ U j) ↔ z ∈ p ∨ ∃ j, z ∈ A j := by
      constructor
      · rintro ⟨j,h⟩
        by_cases jb : j = b
        · exact .inl (box ▸ jb ▸ h)
        · exact .inr ⟨_,other _ jb ▸ h⟩
      · rintro (hp | ⟨j,hj⟩)
        · exact ⟨b,box.symm ▸ hp⟩
        · have ne : j ≠ b := fun he => by simp [he,ab] at hj
          exact ⟨j,(other j ne).symm ▸ hj⟩
    exact eq.trans ((mem z).trans (or_congr_right (oldMem z)))
  · intro j
    rw [other _ (diff j).symm]
    exact goodEmpty ((drop_ _ (picked j)) ▸ good (e j))
  · intro j jb je
    rw [other j jb,← keep j je]; exact good j

end Thomassen.Linkers

namespace Thomassen.Linkers

/-- Split paths and fill the empty slots of a spanning path cover. Since the
flattened sequence is unchanged, vertex coverage and disjointness are preserved. -/
theorem fillPathSlots {V : Type} {R : V → V → Prop} (p : List (List V)) (m : ℕ)
    (slots : p.length ≤ m) (size : m ≤ p.flatten.length) (directed : ∀ q ∈ p, q.IsChain R) :
    ∃ q : List (List V), q.length = m ∧ q.flatten = p.flatten ∧ [] ∉ q ∧
      ∀ s ∈ q, s.IsChain R := by
  classical
  have grow (k : ℕ) (a : List (List V)) (eq : a.length+k = m) (flat : a.flatten = p.flatten)
      (nonempty : [] ∉ a) (chains : ∀ s ∈ a, s.IsChain R) :
      ∃ q : List (List V), q.length = m ∧ q.flatten = p.flatten ∧ [] ∉ q ∧ ∀ s ∈ q, s.IsChain R := by
    induction k generalizing a with
    | zero => exact ⟨a,by omega,flat,nonempty,chains⟩
    | succ k ih =>
      have long : ∃ q ∈ a, 2 ≤ q.length := by
        by_contra! h
        have short (b : List (List V)) (hb : ∀ q ∈ b, q.length < 2) : b.flatten.length ≤ b.length := by
          induction b with
          | nil => rfl
          | cons u b ib =>
            have hu := hb u List.mem_cons_self
            have hrest := ib (fun q hq => hb q (List.mem_cons_of_mem _ hq))
            simp only [List.flatten_cons,List.length_cons,List.length_append]
            omega
        have := short a h
        rw [flat] at this
        omega
      obtain ⟨q,hq,len⟩ := long
      obtain ⟨left,right,heq⟩ := List.append_of_mem hq
      cases q with
      | nil => simp at len
      | cons x q =>
        cases q with
        | nil => simp at len
        | cons y s =>
          subst a
          let b := left ++ [x] :: (y :: s) :: right
          refine ih b ?_ ?_ ?_ ?_
          · simp only [b,List.length_append,List.length_cons] at eq ⊢
            omega
          · simpa [b,List.flatten_append,List.append_assoc] using flat
          · intro h
            have h' : [] ∈ left ∨ [] ∈ right := by simpa [b] using h
            exact nonempty (by simp [h'])
          · intro t ht
            simp only [b,List.mem_append,List.mem_cons] at ht
            rcases ht with h | rfl | rfl | h
            · exact chains _ (List.mem_append_left _ h)
            · simp
            · exact (chains _ (List.mem_append_right _ List.mem_cons_self)).tail
            · exact chains _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  let a := p.filter fun s => s ≠ []
  have n := List.length_filter_le (fun s : List V => decide (s ≠ [])) p
  refine grow (m-a.length) a (by change a.length ≤ p.length at n; omega) List.flatten_filter_ne_nil
    (by simp [a]) (fun s hs => directed s (List.mem_filter.mp hs).1)

end Thomassen.Linkers

namespace Thomassen.Linkers

open Thomassen.Repair.Instructions

theorem normalizeCover {V : Type} [Fintype V] [DecidableEq V] {R : V → V → Prop} {N : ℕ}
    (P : Fin N → List V) (U : Finset V) (size : N ≤ U.card)
    (nd : ∀ j, (P j).Nodup) (ch : ∀ j, (P j).IsChain R)
    (dis : ∀ i j, i ≠ j → ∀ z ∈ P i, z ∉ P j) (mem : ∀ z, z ∈ U ↔ ∃ j, z ∈ P j) :
    ∃ E : Fin N → List V, (∀ j, E j ≠ [] ∧ (E j).Nodup ∧ (E j).IsChain R) ∧
      (∀ i j, i ≠ j → ∀ z ∈ E i, z ∉ E j) ∧ ∀ z, (∃ j, z ∈ E j) ↔ z ∈ U := by
  let l := List.ofFn P
  have flatMem z : z ∈ l.flatten ↔ z ∈ U := by
    simp [l,List.mem_flatten,mem]
  have fs : l.flatten.toFinset = U := Finset.ext fun z => List.mem_toFinset.trans (flatMem z)
  have enough := size.trans ((congrArg Finset.card fs.symm).le.trans (List.toFinset_card_le _))
  have old : l.flatten.Nodup := List.nodup_flatten.mpr ⟨fun _ h => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact nd j,
    List.pairwise_ofFn.mpr (fun {_ _} h => List.disjoint_left.mpr (dis _ _ (ne_of_lt h)))⟩
  obtain ⟨q,len,flat,ne,chains⟩ := fillPathSlots l N (by simp [l]) enough (fun _ h => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h; exact ch j)
  let E (i : Fin N) := q.get (Fin.cast len.symm i)
  have eq : List.ofFn E = q := by
    subst N
    exact List.ofFn_get q
  have nn := List.nodup_flatten.mp (flat.symm ▸ old)
  rw [← eq] at nn
  have sep := List.pairwise_ofFn.mp nn.2
  have here j : E j ∈ q := eq ▸ List.mem_ofFn.mpr ⟨j,rfl⟩
  refine ⟨E,fun j => ⟨fun h => ne (h ▸ here j),nn.1 _ (List.mem_ofFn.mpr ⟨j,rfl⟩),chains _ (here j)⟩,
    fun i j h z hi hj => (lt_or_gt_of_ne h).elim (fun h => sep h hi hj) (fun h => sep h hj hi),?_⟩
  intro z
  rw [← flatMem,← flat,← eq]
  simp [List.mem_flatten]

def cycleNext {r} (i : Fin (r+1)) : Fin (r+1) :=
  if h : i.val+1 < r+1 then ⟨i.val+1,h⟩ else 0

theorem assembleCycle {V : Type} {R : V → V → Prop} {r : ℕ} (E B : Fin (r+1) → List V)
    (path : ∀ i, (E i).Nodup ∧ (E i).IsChain R) (simple : ∀ i, (B i).Nodup)
    (first last : Fin (r+1) → V) (start : ∀ i, (E i).head? = some (first i))
    (finish : ∀ i, (E i).getLast? = some (last i))
    (bridge : ∀ i, (last i :: B i ++ [first (cycleNext i)]).IsChain R)
    (de : ∀ i j, i ≠ j → ∀ z ∈ E i, z ∉ E j)
    (db : ∀ i j, i ≠ j → ∀ z ∈ B i, z ∉ B j)
    (mixed : ∀ i j z, z ∈ E i → z ∉ B j)
    (spans : ∀ z, ∃ i, z ∈ E i ∨ z ∈ B i) :
    ∃ p : List V, p.Nodup ∧ (∀ v, v ∈ p) ∧ (p ++ p.take 1).IsChain R := by
  let C i := E i ++ B i
  have non i : E i ≠ [] := fun h => by have := start i; simp [h] at this
  have pair i : (C i ++ [first (cycleNext i)]).IsChain R := by
    obtain ⟨edge,cont⟩ := List.isChain_cons.mp (bridge i)
    rw [show C i = _ from rfl,List.append_assoc]
    exact (path i).2.append cont (by rw [finish]; simpa using edge)
  have cs i : (C i).head? = some (first i) := (List.head?_append_of_ne_nil _ (non i)).trans (start i)
  have cc i : (C i).IsChain R := (List.isChain_append.mp (pair i)).1
  have arc i z (hz : z ∈ (C i).getLast?) : R z (first (cycleNext i)) :=
    (List.isChain_append.mp (pair i)).2.2 z hz _ rfl
  let lastI := Fin.last r
  have head : (List.finRange (r+1)).head? = some 0 := by simp [List.finRange_succ]
  have tail : (List.finRange (r+1)).getLast? = some lastI := by
    rw [List.getLast?_eq_getElem?, List.length_finRange,List.getElem?_eq_getElem (by simp)]
    simp [lastI,Fin.last]
  have adj : (List.finRange (r+1)).IsChain (fun i j => i.val+1=j.val) := by
    apply List.isChain_iff_getElem.mpr; simp
  obtain ⟨p,pn,pc,ph,pt,pm⟩ := joinInOrder C _ 0 lastI head tail (List.nodup_finRange _)
    (fun _ => List.mem_finRange _) adj (fun i => List.nodup_append.mpr ⟨(path i).1,simple i,
      fun z hz w hw eq => mixed i i z hz (eq.symm ▸ hw)⟩) cc
    (fun i h => by have := cs i; simp [h] at this) (by
      intro i j ne z hz hw
      rcases List.mem_append.mp hz with he | hb <;> rcases List.mem_append.mp hw with he' | hb'
      · exact de i j ne z he he'
      · exact mixed i j z he hb'
      · exact mixed j i z he' hb
      · exact db i j ne z hb hb') (by
      intro i j h z hz w hw
      rw [cs] at hw
      have he : cycleNext i = j := by
        have lt : i.val+1 < r+1 := h ▸ j.isLt
        unfold cycleNext
        rw [dif_pos lt]
        exact Fin.ext h
      simpa only [he,show first j = w by simpa using hw] using arc i z hz)
  refine ⟨p,pn,fun z => (pm z).2 (by obtain ⟨i,hi⟩ := spans z; exact ⟨i,List.mem_append.mpr hi⟩),?_⟩
  have ph' := ph.trans (cs 0)
  obtain ⟨q,eq⟩ := List.head?_eq_some_iff.mp ph'
  have one : p.take 1 = [first 0] := by simp [eq]
  rw [one]
  apply pc.append (by simp)
  intro z hz w hw
  rw [pt] at hz
  have endNext : cycleNext lastI = 0 := by simp [cycleNext,lastI,Fin.last]
  simpa only [endNext,show first 0 = w by simpa using hw] using arc lastI z hz

end Thomassen.Linkers

namespace Thomassen.Linkers

open Thomassen.Repair.Instructions

private abbrev Slots (r : ℕ) := Fin (r+1) ⊕ Fin (r+1) ⊕ (Fin (r+1) × Fin 80)
private abbrev externalSlot {r} (i : Fin (r+1)) : Slots r := .inl i
private abbrev bridgeSlot {r} (i : Fin (r+1)) : Slots r := .inr (.inl i)
private def channels {r} (i : Fin (r+1)) : Fin 80 ↪ Slots r :=
  ⟨fun p => .inr (.inr (i,p)),fun _ _ h => congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj h))⟩

private theorem coreOrThrough {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    [DecidableRel T] {X : Finset V} {t} (L : Linker T t X) (z : V) :
    z ∈ L.vertices ↔ z ∈ L.essential ∨ ∃ j, z ∈ L.path j := by
  rw [L.mem_vertices_iff]
  simp [Linker.essential,Linker.unitCore]

private theorem pathOutsideCore {V : Type} [Fintype V] [DecidableEq V] {T : V → V → Prop}
    [DecidableRel T] {X : Finset V} {t} (L : Linker T t X) (j : Fin (5*t)) {z}
    (hz : z ∈ L.path j) : z ∉ L.essential := by
  intro he
  obtain ⟨i,_,hc⟩ := Finset.mem_biUnion.mp he
  have sep (w : LinkerIndex t) (ne : Sum.inr (Sum.inr j) ≠ w) : z ∉ L.part w :=
    Finset.disjoint_left.mp (L.disjoint _ _ ne) (List.mem_toFinset.mpr hz)
  rcases Finset.mem_union.mp hc with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact sep (.inl (.inl i)) (by simp) h
    · exact sep (.inl (.inr i)) (by simp) h
  · exact sep (.inr (.inl i)) (by simp) h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem spanningReroutingProof : SpanningRerouting := by
  classical
  intro r M
  let s := 2*(3*(M+45)+3*(M+512*r)+2*Fintype.card (Slots r ⊕ Fin 80)+r+1)
  refine ⟨s,?_⟩
  intro V _ _ T _ hl ht deg X small L separate room R sub missing reserve P paths cover dis
  let _ : DecidableRel R := Classical.decRel _
  let outside := Finset.univ \ Finset.univ.biUnion (fun i => (L i).vertices)
  have extMem z : z ∈ outside ↔ ∀ i, z ∉ (L i).vertices := by simp [outside]
  obtain ⟨E,eg,ed,em⟩ := normalizeCover P outside (show r+1 ≤ outside.card from (by omega : r+1 ≤ r+2).trans room)
    (fun j => (paths j).1) (fun j => (paths j).2) dis (fun z => (extMem z).trans (cover z).symm)
  let first i := (E i).head (eg i).1
  let last i := (E i).getLast (eg i).1
  have firstEq i : (E i).head? = some (first i) := List.head?_eq_some_head _
  have lastEq i : (E i).getLast? = some (last i) := List.getLast?_eq_some_getLast _
  let start : Slots r → List V := Sum.elim E (Sum.elim (fun _ => []) (fun p => (L p.1).path p.2))
  have fromE {i z} (hz : z ∈ E i) j : z ∉ (L j).vertices := (extMem z).1 ((em z).1 ⟨i,hz⟩) j
  have fromP {i} {p : Fin 80} {z} (hz : z ∈ (L i).path p) : z ∈ (L i).vertices :=
    (coreOrThrough (L i) z).2 (.inr ⟨p,hz⟩)
  have family : PathFamily R start := by
    refine ⟨?_,?_,?_⟩
    · rintro (i | i | ⟨i,p⟩)
      · exact (eg i).2.1
      · exact List.nodup_nil
      · exact ((L i).through p).2.1
    · rintro (i | i | ⟨i,p⟩)
      · exact (eg i).2.2
      · exact List.IsChain.nil
      · exact (L i).through_chain (reserve i) p
    · rintro (i | i | ⟨i,p⟩) (j | j | ⟨j,q⟩) ne z hi hj
      all_goals try first | exact (show z ∉ ([] : List V) from List.not_mem_nil) hi | exact (show z ∉ ([] : List V) from List.not_mem_nil) hj
      · exact ed i j (fun e => ne (e ▸ rfl)) z hi hj
      · exact fromE hi j (fromP (i := j) (p := q) hj)
      · exact fromE hj i (fromP (i := i) (p := p) hi)
      · by_cases h : i = j
        · subst j
          have hpq : p ≠ q := fun e => ne (e ▸ rfl)
          exact Finset.disjoint_left.mp ((L i).disjoint (.inr (.inr p)) (.inr (.inr q)) (by simpa using hpq))
            (List.mem_toFinset.mpr hi) (List.mem_toFinset.mpr hj)
        · exact Finset.disjoint_left.mp (separate i j h) (fromP (i := i) (p := p) hi) (fromP (i := j) (p := q) hj)
  have degreeBound : 2*(3*(X.card+45)+3*(X.card+512*r)+2*Fintype.card (Slots r ⊕ Fin 80)+r+1) ≤ s := by
    dsimp only [s]; omega
  have state (k : ℕ) (hk : k ≤ r+1) :
      ∃ A : Slots r → List V, PathFamily R A ∧
        (∀ z, (∃ j, z ∈ A j) ↔ ∀ i : Fin (r+1), k ≤ i.val → z ∉ (L i).essential) ∧
        (∀ i, (A (externalSlot i)).head? = some (first i) ∧ (A (externalSlot i)).getLast? = some (last i)) ∧
        (∀ i : Fin (r+1), k ≤ i.val → A (bridgeSlot i) = [] ∧ ∀ p,
          (A (channels i p)).head? = ((L i).path p).head? ∧ (A (channels i p)).getLast? = ((L i).path p).getLast?) ∧
        (∀ i : Fin (r+1), i.val < k → (last i :: A (bridgeSlot i) ++ [first (cycleNext i)]).IsChain R ∧
          ∀ p, A (channels i p) = []) := by
    induction k with
    | zero =>
      refine ⟨start,family,?_,fun i => ⟨firstEq i,lastEq i⟩,fun _ _ => ⟨rfl,fun _ => ⟨rfl,rfl⟩⟩,
        fun _ h => (Nat.not_lt_zero _ h).elim⟩
      intro z
      constructor
      · rintro ⟨j,hj⟩ i _ hc
        rcases j with j | j | ⟨j,p⟩
        · exact fromE hj i ((coreOrThrough (L i) z).2 (.inl hc))
        · exact List.not_mem_nil hj
        · by_cases eq : j = i
          · subst j; exact pathOutsideCore (L i) p hj hc
          · exact Finset.disjoint_left.mp (separate j i eq) (fromP (i := j) (p := p) hj) ((coreOrThrough (L i) z).2 (.inl hc))
      · intro h
        by_cases ex : ∃ i, z ∈ (L i).vertices
        · obtain ⟨i,hi⟩ := ex
          obtain ⟨p,hp⟩ := ((coreOrThrough (L i) z).1 hi).resolve_left (h i (Nat.zero_le _))
          exact ⟨channels i p,hp⟩
        · obtain ⟨i,hi⟩ := (em z).2 ((extMem _).2 (fun i hi => ex ⟨i,hi⟩))
          exact ⟨externalSlot i,hi⟩
    | succ k ih =>
      obtain ⟨A,hA,contents,ends,waiting,done_⟩ := ih (by omega)
      let i : Fin (r+1) := ⟨k,by omega⟩
      obtain ⟨blank,he⟩ := waiting i le_rfl
      have neB (p : Fin 80) : bridgeSlot i ≠ channels i p := by intro h; cases h
      have outsideX (z : V) (hz : z ∉ X) : ∃ j, z ∈ A j := (contents z).2 (by
        intro j _ hj
        obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hj
        exact hz ((L j).unitCore_exception b hb))
      obtain ⟨U,hU,mem,linked,released,unchanged⟩ := consumeLinker (L i) hl ht sub missing (reserve i) A hA
        (channels i) (bridgeSlot i) blank neB (fun p => (he p).1) (fun p => (he p).2)
        (fun j z hz => (contents z).1 ⟨j,hz⟩ i le_rfl) outsideX (last i) (first (cycleNext i)) s degreeBound deg
      have otherB j (ne : j ≠ i) : GoodSlot R (A (bridgeSlot j)) (U (bridgeSlot j)) :=
        unchanged _ (by simpa using ne) (by rintro ⟨p,h⟩; cases h)
      have otherC j (ne : j ≠ i) p : GoodSlot R (A (channels j p)) (U (channels j p)) :=
        unchanged _ (by intro h; cases h) (by rintro ⟨q,h⟩; exact ne (congrArg Prod.fst (Sum.inr.inj (Sum.inr.inj h))).symm)
      refine ⟨U,hU,?_,?_,?_,?_⟩
      · intro z
        rw [mem,contents]
        constructor
        · rintro (hc | h) j hj
          · exact Finset.disjoint_left.mp (separate i j (fun eq => by have := congrArg Fin.val eq; change k = j.val at this; omega))
              ((coreOrThrough (L i) z).2 (.inl hc)) ∘ (fun hj => (coreOrThrough (L j) z).2 (.inl hj))
          · exact h j (by omega)
        · intro h
          by_cases hc : z ∈ (L i).essential
          · exact .inl hc
          · exact .inr (fun j hj => by
              by_cases eq : i = j
              · exact eq ▸ hc
              · exact h j (by have : k ≠ j.val := fun e => eq (Fin.ext e); omega))
      · intro j
        have g := unchanged (externalSlot j) (by simp) (by rintro ⟨_,h⟩; cases h)
        exact ⟨g.head.trans (ends j).1,g.last.trans (ends j).2⟩
      · intro j hj
        have ne : j ≠ i := fun h => by have := congrArg Fin.val h; change j.val = k at this; omega
        obtain ⟨emp,m⟩ := waiting j (by omega)
        exact ⟨List.head?_eq_none_iff.mp ((otherB j ne).head.trans (by simp [emp])),
          fun p => ⟨(otherC j ne p).head.trans (m p).1,(otherC j ne p).last.trans (m p).2⟩⟩
      · intro j hj
        by_cases eq : j = i
        · exact eq ▸ ⟨linked,released⟩
        · have lt : j.val < k := by have : j.val ≠ k := fun h => eq (Fin.ext h); omega
          obtain ⟨prev,nil⟩ := done_ j lt
          have g := otherB j eq
          have old : ([last j] ++ A (bridgeSlot j) ++ [first (cycleNext j)]).IsChain R := prev
          exact ⟨(Thomassen.Repair.replaceSegment old g.chain g.head g.last).1,fun p =>
            List.head?_eq_none_iff.mp ((otherC j eq p).head.trans (by simp [nil]))⟩
  obtain ⟨A,hA,contents,ends,_,done_⟩ := state (r+1) le_rfl
  apply assembleCycle (fun i => A (externalSlot i)) (fun i => A (bridgeSlot i))
    (fun i => ⟨hA.simple _,hA.chain _⟩) (fun _ => hA.simple _) first last (fun i => (ends i).1)
    (fun i => (ends i).2) (fun i => (done_ i i.isLt).1)
    (fun i j ne => hA.disjoint _ _ (by simpa using ne))
    (fun i j ne => hA.disjoint _ _ (by simpa using ne))
    (fun i j => hA.disjoint _ _ (by simp))
  intro z
  obtain ⟨j,hj⟩ := (contents z).2 (fun i h => (Nat.not_le_of_lt i.isLt h).elim)
  rcases j with i | i | ⟨i,p⟩
  · exact ⟨i,.inl hj⟩
  · exact ⟨i,.inr hj⟩
  · exact False.elim (List.not_mem_nil ((done_ i i.isLt).2 p ▸ hj))

end Thomassen.Linkers

theorem OMA.solution : type_of% @OMA.S_opg_edge_disjoint_hamilton_cycles.main :=
  Thomassen.conditionalSolution Thomassen.Linkers.spanningReroutingProof
