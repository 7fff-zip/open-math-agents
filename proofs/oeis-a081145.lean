import OMAStatements.S_oeis_a081145

/-!
# The Slater–Vélez difference permutation

Slater and Vélez (*Pacific Journal of Mathematics* 71, 1977, Theorem 1)
prove that the terms of the greedy sequence exhaust the positive integers.
Floros (arXiv:2610.15860, Theorem 1) proves the same for successive absolute
differences.

A missing difference would pair sufficiently large ascending vertices
with descending vertices by translation. The proof compares the resulting
ascent count bound with a sum lower bound obtained from the two injective
maps given by successors and differences.
-/
namespace SlaterVelez

open OMA.S_oeis_a081145
open scoped BigOperators

private def delta (s : ℕ → ℕ) (i : ℕ) : ℤ :=
  |(s (i + 1) : ℤ) - s i|

private theorem positive_values {s : ℕ → ℕ} (h1 : s 1 = 1)
    (hr : ∀ n, 2 ≤ n → Rule s n) (i : ℕ) (hi : 1 ≤ i) : 0 < s i := by
  by_cases he : i = 1
  · rw [he, h1]
    decide
  · exact (hr i (by omega)).1.1

private theorem value_neq {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : s i ≠ s j :=
  (hr j (by omega)).1.2.1 i hi hij

private theorem values_injective {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n) :
    Set.InjOn s (Set.Ici 1) := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hl | he | hg
  · exact (value_neq hr hi hl h).elim
  · exact he
  · exact (value_neq hr hj hg h.symm).elim

private theorem delta_positive {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n)
    {i : ℕ} (hi : 1 ≤ i) : 0 < delta s i := by
  have hn : s i ≠ s (i+1) := value_neq hr hi (Nat.lt_succ_self i)
  apply abs_pos.mpr
  omega

private theorem delta_neq {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : delta s j ≠ delta s i := by
  have h := (hr (j + 1) (by omega)).1.2.2 (i + 1) (by omega) (by omega)
  simpa only [delta, Nat.add_sub_cancel] using h

private theorem differences_injective {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n) :
    Set.InjOn (delta s) (Set.Ici 1) := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hl | he | hg
  · exact (delta_neq hr hi hl h.symm).elim
  · exact he
  · exact (delta_neq hr hj hg h).elim

private theorem pos_values_unbounded {s : ℕ → ℕ} (hi : Set.InjOn s (Set.Ici 1)) (B : ℕ) :
    ∃ i, 1 ≤ i ∧ B < s i := by
  by_contra! h
  have hf : (Set.Ici (1 : ℕ)).Finite :=
    Set.Finite.of_injOn (t := Set.Iic B) (fun i hi => h i hi) hi (Set.finite_Iic B)
  obtain ⟨M,hM⟩ := hf.bddAbove
  have hm := hM (show M + 1 ∈ Set.Ici (1 : ℕ) from by simp)
  exact Nat.not_succ_le_self M hm

/-- The term-surjectivity argument of Slater and Vélez. -/
private theorem values_surjective {s : ℕ → ℕ} (h1 : s 1 = 1)
    (hr : ∀ n, 2 ≤ n → Rule s n) :
    ∀ v : ℕ, 0 < v → ∃ i, 1 ≤ i ∧ s i = v := by
  classical
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    by_contra hm
    have hmissing (i : ℕ) (hi : 1 ≤ i) : s i ≠ v := fun he => hm ⟨i,hi,he⟩
    let f (x : ℕ) : ℕ :=
      if h : 0 < x ∧ x < v then Classical.choose (ih x h.2 h.1) else 0
    have hf (x : ℕ) (hx : x ∈ Finset.Ico 1 v) : 1 ≤ f x ∧ s (f x) = x := by
      have h : 0 < x ∧ x < v := by simpa [Nat.succ_le_iff] using Finset.mem_Ico.mp hx
      simpa only [f, dif_pos h] using Classical.choose_spec (ih x h.2 h.1)
    let K := 1 + ∑ x ∈ Finset.Ico 1 v, f x
    have hK : 1 ≤ K := by dsimp [K]; omega
    have late (i : ℕ) (hi : K < i) : v < s i := by
      have hpos := positive_values h1 hr i (by omega)
      by_contra! hb
      have hlt : s i < v := lt_of_le_of_ne hb (hmissing i (by omega))
      have hmem : s i ∈ Finset.Ico 1 v := Finset.mem_Ico.mpr ⟨hpos,hlt⟩
      have hsum : f (s i) ≤ ∑ x ∈ Finset.Ico 1 v, f x := Finset.single_le_sum (by omega) hmem
      have hfi := hf (s i) hmem
      have he := values_injective hr (show f (s i) ∈ Set.Ici 1 from hfi.1)
          (show 1 ≤ i by omega) hfi.2
      dsimp [K] at hi
      omega
    let E := ∑ i ∈ Finset.range (K + 2), s i
    let B := v + 1 + E
    have initial_bound {i : ℕ} (hi : i < K + 2) : s i ≤ E :=
      Finset.single_le_sum (by omega) (Finset.mem_range.mpr hi)
    let hex := pos_values_unbounded (values_injective hr) B
    let r := Nat.find hex
    have hr0 : 1 ≤ r ∧ B < s r := Nat.find_spec hex
    have hrK : K + 1 < r := by
      by_contra! h
      have hs := initial_bound (show r < K+2 by omega)
      dsimp [B] at hr0
      omega
    have hrec {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ r) : s i ≤ s r := by
      rcases lt_or_eq_of_le hle with hlt | he
      · have hn := Nat.find_min hex hlt
        have hib : s i ≤ B := Nat.le_of_not_gt (fun hp => hn ⟨hi,hp⟩)
        exact hib.trans (Nat.le_of_lt hr0.2)
      · rw [he]
    have hvr : (v : ℤ) - s r ≤ 0 := by dsimp [B] at hr0; omega
    have cand : v ∈ {w : ℕ | 0 < w ∧ (∀ i, 1 ≤ i → i < r + 1 → s i ≠ w) ∧
        ∀ k, 2 ≤ k → k < r+1 → |(w : ℤ) - s (r+1-1)| ≠ |(s k : ℤ) - s (k-1)|} := by
      refine ⟨hv, fun i hi _ => hmissing i hi, ?_⟩
      intro k hk hk'
      rw [Nat.add_sub_cancel, abs_of_nonpos hvr]
      apply ne_of_gt
      apply abs_lt.mpr
      by_cases he : k ≤ K + 1
      · have hk₁ := initial_bound (show k < K+2 by omega)
        have hk₀ := initial_bound (show k - 1 < K+2 by omega)
        dsimp [B] at hr0
        omega
      · have hk₁ := late k (by omega)
        have hk₀ := late (k-1) (by omega)
        have H₁ := hrec (i := k) (by omega) (by omega)
        have H₀ := hrec (i := k-1) (by omega) (by omega)
        omega
    have hmin : s (r+1) ≤ v := (hr (r+1) (by omega)).2 cand
    exact (late (r+1) (by omega)).not_ge hmin

end SlaterVelez
namespace SlaterVelez

open scoped BigOperators

private abbrev initialSegment (X : ℕ) : Finset ℕ :=
  Finset.Icc 1 X

private theorem card_prefix (X : ℕ) : (initialSegment X).card = X := by
  simp [initialSegment]

private theorem sum_prefix (X : ℕ) :
    2 * (∑ v ∈ initialSegment X, v) = X * (X + 1) := by
  have hset : initialSegment X = (Finset.range (X + 1)).erase 0 := by
    ext i
    simp [initialSegment]
    omega
  rw [hset]
  have hsum := Finset.sum_erase_add (s := Finset.range (X + 1)) (f := fun v : ℕ => v)
    (Finset.mem_range.mpr (Nat.succ_pos X) : 0 ∈ Finset.range (X + 1))
  rw [add_zero] at hsum
  rw [hsum, mul_comm 2, Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]

private theorem prefix_lower_sum (P : Finset ℕ) (m : ℕ)
    (h : ∀ v ∈ P, m * (P.filter (· ≤ v)).card ≤ v) :
    m * P.card * (P.card + 1) ≤ 2 * ∑ v ∈ P, v := by
  revert h
  refine Finset.strongInductionOn P ?_
  intro P ih h
  by_cases hP : P.Nonempty
  · let v := P.max' hP
    have hv : v ∈ P := Finset.max'_mem _ _
    let Q := P.erase v
    have hQ : Q ⊂ P := Finset.erase_ssubset hv
    have hcard : Q.card + 1 = P.card := Finset.card_erase_add_one hv
    have hsum : (∑ w ∈ Q, w) + v = ∑ w ∈ P, w := Finset.sum_erase_add _ _ hv
    have hfilter : P.filter (· ≤ v) = P :=
      Finset.filter_true_of_mem fun w hw => Finset.le_max' _ _ hw
    have hmax := h v hv
    rw [hfilter] at hmax
    have hsmall := ih Q hQ (fun w hw =>
      (Nat.mul_le_mul_left m (Finset.card_le_card (Finset.filter_subset_filter _ hQ.subset))).trans
        (h w (hQ.subset hw)))
    calc
      m * P.card * (P.card + 1) = m * Q.card * (Q.card + 1) + 2 * (m * P.card) := by
        rw [← hcard]
        ring
      _ ≤ 2 * (∑ w ∈ Q, w) + 2 * v := Nat.add_le_add hsmall (Nat.mul_le_mul_left 2 hmax)
      _ = 2 * ∑ w ∈ P, w := by rw [← hsum]; ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hP]

private theorem injective_sum_lower (Q : Finset ℕ) (f : ℕ → ℕ)
    (hpos : ∀ x ∈ Q, 1 ≤ f x) (hinj : Set.InjOn f (Q : Set ℕ)) :
    Q.card * (Q.card + 1) ≤ 2 * ∑ v ∈ Q, f v := by
  let R := Q.image f
  have hc : R.card = Q.card := Finset.card_image_of_injOn hinj
  have hsum : (∑ x ∈ R, x) = ∑ x ∈ Q, f x := Finset.sum_image hinj
  have h := prefix_lower_sum R 1 (fun v hv => by
    rw [one_mul]
    calc
      (R.filter (· ≤ v)).card ≤ (initialSegment v).card := by
        apply Finset.card_le_card
        intro w hw
        obtain ⟨hwr,hlt⟩ := Finset.mem_filter.mp hw
        obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hwr
        exact Finset.mem_Icc.mpr ⟨hpos u hu,hlt⟩
      _ = v := card_prefix v)
  rw [one_mul, hc, hsum] at h
  exact h

private def ascents (g : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (initialSegment X).filter fun v => v < g v

private theorem ascents_subset {g : ℕ → ℕ} {X Y : ℕ} (h : X ≤ Y) :
    ascents g X ⊆ ascents g Y := by
  intro v hv
  obtain ⟨hx,hv⟩ := Finset.mem_filter.mp hv
  obtain ⟨hp,hl⟩ := Finset.mem_Icc.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp,hl.trans h⟩,hv⟩

private theorem enough_ascents {g : ℕ → ℕ}
    (h : ∀ X, ∃ v, X < v ∧ v < g v) (C : ℕ) :
    ∃ X, C ≤ (ascents g X).card := by
  induction C with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ C ih =>
    obtain ⟨X,hX⟩ := ih
    obtain ⟨v,hv,hvg⟩ := h X
    have hn : v ∉ ascents g X := by
      intro hp
      exact hv.not_ge (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
    have hs : insert v (ascents g X) ⊆ ascents g v := by
      intro u hu
      rcases Finset.mem_insert.mp hu with he | ha
      · subst u
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩,hvg⟩
      · exact ascents_subset hv.le ha
    have hc := Finset.card_le_card hs
    rw [Finset.card_insert_of_notMem hn] at hc
    exact ⟨v,by omega⟩

/-- The ascending vertices have an unbounded surplus over half the prefix. -/
private theorem no_ascent_bound (g d : ℕ → ℕ)
    (hup : ∀ X, ∃ v, X < v ∧ v < g v)
    (gpos : ∀ v, 1 ≤ v → 1 ≤ g v) (dpos : ∀ v, 1 ≤ v → 1 ≤ d v)
    (ginj : Set.InjOn g (Set.Ici 1)) (dinj : Set.InjOn d (Set.Ici 1))
    (gap : ∀ v, 1 ≤ v → g v + d v = v + (if v < g v then 2 * d v else 0))
    (C : ℕ) (hbound : ∀ X, 2 * (ascents g X).card ≤ X + 2 * C) : False := by
  classical
  obtain ⟨M,hM⟩ := enough_ascents hup C
  let F := ascents g M
  let A (X : ℕ) := ascents g X \ F
  have A_density (X : ℕ) : 2 * (A X).card ≤ X := by
    rcases le_total M X with h | h
    · have hsub : F ⊆ ascents g X := ascents_subset h
      have hcard : (A X).card = (ascents g X).card - F.card := Finset.card_sdiff_of_subset hsub
      have hc : C ≤ F.card := hM
      have hbound' := hbound X
      omega
    · have hsub : ascents g X ⊆ F := ascents_subset h
      have hnil : A X = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hsub
      simp [hnil]
  let E := ∑ v ∈ F, 2 * d v
  let X := 2 * E + 1
  let P := A X
  let Q := initialSegment X \ P
  have hPsub : P ⊆ initialSegment X := fun v hv => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).1
  have hQsub : Q ⊆ initialSegment X := Finset.sdiff_subset
  have hP : P.card * (P.card + 1) ≤ ∑ v ∈ P, v := by
    have h := prefix_lower_sum P 2 (fun v hv => by
      have hs : P.filter (· ≤ v) ⊆ A v := by
        intro w hw
        obtain ⟨hw,hle⟩ := Finset.mem_filter.mp hw
        obtain ⟨hwa,hwf⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨hwint,hup⟩ := Finset.mem_filter.mp hwa
        have hpos := (Finset.mem_Icc.mp hwint).1
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos,hle⟩,hup⟩,hwf⟩
      exact (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)).trans (A_density v))
    rw [Nat.mul_assoc] at h
    omega
  have hQpos {v : ℕ} (hv : v ∈ Q) : 1 ≤ v := (Finset.mem_Icc.mp (hQsub hv)).1
  have hg := injective_sum_lower Q g (fun v hv => gpos v (hQpos hv))
    (fun v hv w hw => ginj (hQpos hv) (hQpos hw))
  have hd := injective_sum_lower Q d (fun v hv => dpos v (hQpos hv))
    (fun v hv w hw => dinj (hQpos hv) (hQpos hw))
  have hE : ∑ v ∈ Q.filter (fun v => v < g v), 2 * d v ≤ E := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨hv,hgv⟩ := Finset.mem_filter.mp hv
      obtain ⟨hmem,hn⟩ := Finset.mem_sdiff.mp hv
      have hasc : v ∈ ascents g X := Finset.mem_filter.mpr ⟨hmem,hgv⟩
      by_contra! hh
      exact hn (Finset.mem_sdiff.mpr ⟨hasc,hh⟩)
    · intro v _ _
      omega
  have hgd : (∑ v ∈ Q, g v) + (∑ v ∈ Q, d v) ≤ (∑ v ∈ Q, v) + E := by
    have heq : (∑ v ∈ Q, (g v + d v)) =
        (∑ v ∈ Q, (v + (if v < g v then 2 * d v else 0))) :=
      Finset.sum_congr rfl (fun v hv => gap v (hQpos hv))
    rw [← Finset.sum_add_distrib, heq, Finset.sum_add_distrib, ← Finset.sum_filter]
    exact Nat.add_le_add_left hE _
  have hQ : Q.card * (Q.card + 1) ≤ (∑ v ∈ Q, v) + E := by omega
  have hc : P.card + Q.card = X := by
    rw [← card_prefix X, Nat.add_comm]
    exact Finset.card_sdiff_add_card_eq_card hPsub
  have hsum : (∑ v ∈ P, v) + (∑ v ∈ Q, v) = ∑ v ∈ initialSegment X, v := by
    rw [Nat.add_comm]
    exact Finset.sum_sdiff hPsub
  have htot := sum_prefix X
  have hpoly : X * (X + 1) = (P.card + Q.card) * (P.card + Q.card + 1) := by rw [hc]
  rw [hpoly] at htot
  have hquad : P.card * (P.card + 1) + Q.card * (Q.card + 1) ≤
      (∑ v ∈ initialSegment X, v) + E := by omega
  have he : X = 2 * E + 1 := rfl
  zify at hc htot hquad he
  nlinarith [sq_nonneg ((P.card : ℤ) - Q.card)]

end SlaterVelez
namespace SlaterVelez

open OMA.S_oeis_a081145
open scoped BigOperators

private abbrev Visits (s : ℕ → ℕ) := ∀ v : ℕ, 0 < v → ∃ i, 1 ≤ i ∧ s i = v

private noncomputable def occurrence {s : ℕ → ℕ} (hs : Visits s) (v : ℕ) : ℕ :=
  if hp : 0 < v then Classical.choose (hs v hp) else 0

private theorem occurrence_spec {s : ℕ → ℕ} (hs : Visits s) {v : ℕ} (hv : 0 < v) :
    1 ≤ occurrence hs v ∧ s (occurrence hs v) = v := by
  simpa only [occurrence, dif_pos hv] using Classical.choose_spec (hs v hv)

private noncomputable def successor {s : ℕ → ℕ} (hs : Visits s) (v : ℕ) : ℕ :=
  s (occurrence hs v + 1)

private noncomputable def vertexDist {s : ℕ → ℕ} (hs : Visits s) (v : ℕ) : ℕ :=
  ((successor hs v : ℤ) - v).natAbs

private theorem vertexDist_eq {s : ℕ → ℕ} (hs : Visits s) {v : ℕ} (hv : 0 < v) :
    (vertexDist hs v : ℤ) = delta s (occurrence hs v) := by
  rw [vertexDist, Int.natCast_natAbs, delta, successor]
  exact congrArg (fun w : ℕ => |(s (occurrence hs v + 1) : ℤ) - w|)
    (occurrence_spec hs hv).2.symm

private theorem successor_inj {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n) (hs : Visits s) :
    Set.InjOn (successor hs) (Set.Ici 1) := by
  intro v hv w hw he
  have hv' := occurrence_spec hs (show 0 < v from hv)
  have hw' := occurrence_spec hs (show 0 < w from hw)
  have he' := values_injective hr (show 1 ≤ occurrence hs v + 1 by omega)
    (show 1 ≤ occurrence hs w + 1 by omega) he
  have hp : occurrence hs v = occurrence hs w := by omega
  exact hv'.2.symm.trans ((congrArg s hp).trans hw'.2)

private theorem vertexDist_inj {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n) (hs : Visits s) :
    Set.InjOn (vertexDist hs) (Set.Ici 1) := by
  intro v hv w hw he
  have hv' := occurrence_spec hs (show 0 < v from hv)
  have hw' := occurrence_spec hs (show 0 < w from hw)
  have hh := congrArg (fun m : ℕ => (m : ℤ)) he
  rw [vertexDist_eq hs hv, vertexDist_eq hs hw] at hh
  have hp := differences_injective hr hv'.1 hw'.1 hh
  exact hv'.2.symm.trans ((congrArg s hp).trans hw'.2)

private theorem vertexDist_pos {s : ℕ → ℕ} (hr : ∀ n, 2 ≤ n → Rule s n)
    (hs : Visits s) {v : ℕ} (hv : 1 ≤ v) : 1 ≤ vertexDist hs v := by
  have hd := delta_positive hr (occurrence_spec hs hv).1
  rw [← vertexDist_eq hs hv] at hd
  omega

private theorem vertexGap {s : ℕ → ℕ} (hs : Visits s) (v : ℕ) :
    successor hs v + vertexDist hs v =
      v + (if v < successor hs v then 2 * vertexDist hs v else 0) := by
  have hcast : (vertexDist hs v : ℤ) = |(successor hs v : ℤ) - v| := by
    rw [vertexDist, Int.natCast_natAbs]
  by_cases h : v < successor hs v
  · rw [if_pos h]
    rw [abs_of_nonneg (by omega : 0 ≤ (successor hs v : ℤ) - v)] at hcast
    omega
  · rw [if_neg h]
    rw [abs_of_nonpos (by omega : (successor hs v : ℤ) - v ≤ 0)] at hcast
    omega

private theorem escape_bounded {f : ℕ → ℕ} (h : Set.InjOn f (Set.Ici 1)) (B : ℕ) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ v, L ≤ v → B < f v := by
  let P : Set ℕ := {v | 1 ≤ v ∧ f v ≤ B}
  have hf : P.Finite := Set.Finite.of_injOn (t := Set.Iic B)
    (fun v hv => hv.2) (fun v hv w hw => h hv.1 hw.1) (Set.finite_Iic B)
  obtain ⟨M,hM⟩ := hf.bddAbove
  refine ⟨M+1,by omega,?_⟩
  intro v hv
  by_contra! hn
  have he : v ≤ M := hM (show v ∈ P from ⟨by omega,hn⟩)
  omega

private theorem ascending_vertices_unbounded {s : ℕ → ℕ} (h1 : s 1 = 1)
    (hr : ∀ n, 2 ≤ n → Rule s n) (hs : Visits s) (X : ℕ) :
    ∃ v, X < v ∧ v < successor hs v := by
  obtain ⟨L,hL,hlarge⟩ := escape_bounded (values_injective hr) X
  have hidx : ∃ i, L ≤ i ∧ s i < s (i+1) := by
    by_contra! hn
    have small (t : ℕ) : s (L+t) + t ≤ s L := by
      induction t with
      | zero => simp
      | succ t ih =>
        have hle := hn (L+t) (by omega)
        have hne : s (L+t) ≠ s (L+t+1) := value_neq hr (by omega) (by omega)
        have he : L+(t+1) = L+t+1 := by omega
        rw [he]
        omega
    have := small (s L + 1)
    omega
  obtain ⟨i,hi,ha⟩ := hidx
  have hpos := positive_values h1 hr i (by omega)
  have hv := occurrence_spec hs hpos
  have he := values_injective hr hv.1 (show 1 ≤ i by omega) hv.2
  refine ⟨s i, hlarge i hi, ?_⟩
  simpa only [successor, he] using ha

private theorem greedy_le_of_unused_gap {s : ℕ → ℕ} (h1 : s 1 = 1)
    (hr : ∀ n, 2 ≤ n → Rule s n) {h i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hmiss : ∀ k, 1 ≤ k → delta s k ≠ (h : ℤ))
    (hd : |(s j : ℤ) - s i| = (h : ℤ)) :
    s (i+1) ≤ s j := by
  apply (hr (i+1) (by omega)).2
  refine ⟨positive_values h1 hr j (by omega), fun k hk hki => value_neq hr hk (by omega), ?_⟩
  intro k hk _
  rw [Nat.add_sub_cancel, hd]
  have he : k-1+1 = k := by omega
  have hno := hmiss (k-1) (by omega)
  rw [delta, he] at hno
  exact hno.symm

private theorem translated_descent {s : ℕ → ℕ} (h1 : s 1 = 1)
    (hr : ∀ n, 2 ≤ n → Rule s n) (hs : Visits s)
    {h v : ℕ} (hh : 0 < h) (hv : 0 < v)
    (hmiss : ∀ k, 1 ≤ k → delta s k ≠ (h : ℤ))
    (hasc : v < successor hs v) (hlarge : h < vertexDist hs v) :
    successor hs (v+h) < v+h := by
  let i := occurrence hs v
  let j := occurrence hs (v+h)
  have hi : 1 ≤ i ∧ s i = v := occurrence_spec hs hv
  have hj : 1 ≤ j ∧ s j = v+h := occurrence_spec hs (by omega)
  have he : |(s j : ℤ) - s i| = (h : ℤ) := by
    rw [hi.2,hj.2,abs_of_nonneg (by omega)]
    omega
  have hlt : j < i := by
    by_contra! hn
    have hne : i ≠ j := by
      intro he
      rw [he, hj.2] at hi
      omega
    have hl := greedy_le_of_unused_gap h1 hr hi.1 (lt_of_le_of_ne hn hne) hmiss he
    have hc : (vertexDist hs v : ℤ) = (successor hs v : ℤ) - v := by
      rw [vertexDist, Int.natCast_natAbs, abs_of_nonneg (by omega)]
    change successor hs v ≤ s j at hl
    omega
  have he' : |(s i : ℤ) - s j| = (h : ℤ) := (abs_sub_comm _ _).trans he
  have hle := greedy_le_of_unused_gap h1 hr hj.1 hlt hmiss he'
  change successor hs (v+h) ≤ s i at hle
  omega

private theorem translated_bound (g : ℕ → ℕ) {h L : ℕ}
    (hdown : ∀ v : ℕ, 1 ≤ v → L ≤ v → v < g v → g (v+h) < v+h) (X : ℕ) :
    2 * (ascents g X).card ≤ X + 2*(L+h) := by
  let P := (ascents g X).filter fun v => L ≤ v
  let U := P.image (· + h)
  have hU : U.card = P.card := Finset.card_image_of_injOn (fun a _ b _ hab => by omega)
  have hp {v : ℕ} (hv : v ∈ P) :
      (1 ≤ v ∧ v ≤ X) ∧ v < g v ∧ L ≤ v := by
    obtain ⟨ha,hl⟩ := Finset.mem_filter.mp hv
    obtain ⟨hv,hg⟩ := Finset.mem_filter.mp ha
    exact ⟨Finset.mem_Icc.mp hv,hg,hl⟩
  have hdis : Disjoint P U := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    have ht := hp hw
    exact (Nat.not_lt_of_ge (hdown w ht.1.1 ht.2.2 ht.2.1).le) (hp hv).2.1
  have hsubset : P ∪ U ⊆ initialSegment (X+h) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hp' | hu
    · obtain ⟨hpos,hx⟩ := (hp hp').1
      exact Finset.mem_Icc.mpr ⟨hpos,by omega⟩
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hpos,hx⟩ := (hp hw).1
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := Finset.card_le_card hsubset
  rw [Finset.card_union_of_disjoint hdis, hU, card_prefix] at hc
  have hsmall : ascents g X ⊆ P ∪ initialSegment L := by
    intro v hv
    by_cases he : L ≤ v
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hv,he⟩))
    · exact Finset.mem_union.mpr (Or.inr
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1, by omega⟩))
  have hcle := (Finset.card_le_card hsmall).trans (Finset.card_union_le _ _)
  rw [card_prefix] at hcle
  omega

theorem difference_bijection (s : ℕ → ℕ) (h1 : s 1 = 1)
    (hr : ∀ n, 2 ≤ n → Rule s n) :
    Set.BijOn (fun n => |(s (n + 1) : ℤ) - s n|) {n : ℕ | 1 ≤ n} {m : ℤ | 1 ≤ m} := by
  have hv := values_surjective h1 hr
  refine ⟨fun i hi => ?_, differences_injective hr, ?_⟩
  · have h := delta_positive hr (show 1 ≤ i from hi)
    change 1 ≤ delta s i
    omega
  · intro m hm
    by_contra! hn
    let h := m.toNat
    have hm' : 1 ≤ m := hm
    have hcast : (h : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have hh : 0 < h := by omega
    have hmiss (i : ℕ) (hi : 1 ≤ i) : delta s i ≠ (h : ℤ) := by
      rw [hcast]
      intro he
      exact hn ⟨i,hi,he⟩
    obtain ⟨L,_,hL⟩ := escape_bounded (vertexDist_inj hr hv) h
    have hbound X := translated_bound (successor hv) (h := h) (L := L)
      (fun v hv' hvL ha => translated_descent h1 hr hv hh hv' hmiss ha (hL v hvL)) X
    exact no_ascent_bound (successor hv) (vertexDist hv)
      (ascending_vertices_unbounded h1 hr hv)
      (fun v _ => positive_values h1 hr (occurrence hv v+1) (by omega))
      (fun _ h => vertexDist_pos hr hv h)
      (successor_inj hr hv) (vertexDist_inj hr hv) (fun v _ => vertexGap hv v)
      (L+h) hbound

end SlaterVelez

theorem OMA.solution : type_of% @OMA.S_oeis_a081145.main :=
  SlaterVelez.difference_bijection
