import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1

/-!
# Ordinary and three-point tip lines

Below four points of occupancy, an ordered tip pair lies on an ordinary
line or has a third point. Third points in the base and third points
sharing witnesses contribute a lower-order term.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Charge each pair to one witness set and one pencil through its anchor. -/
theorem card_by_anchors {α β γ : Type*} [DecidableEq α] [DecidableEq γ]
    (R : Finset γ) (A : Finset α) (P : α → Finset β)
    (anchor : γ → α) (rel : γ → β → Prop) (m : ℕ)
    (has : ∀ t∈R, anchor t ∈ A ∧ ∃ b∈P (anchor t), rel t b)
    (unique : ∀ t∈R, ∀ u∈R, anchor t = anchor u → ∀ b, rel t b → rel u b → t = u)
    (cap : ∀ a∈A, (P a).card ≤ m) :
    R.card ≤ A.card * m := by
  classical
  let F (a : α) (b : β) := R.filter (fun t => anchor t = a ∧ rel t b)
  have hF a b : (F a b).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t ht u hu
    obtain ⟨ht, ha, htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hu, hb, hur⟩ := Finset.mem_filter.mp hu
    exact unique t ht u hu (ha.trans hb.symm) b htr hur
  have cover : R ⊆ A.biUnion (fun a => (P a).biUnion (F a)) := by
    intro t ht
    obtain ⟨ha, b, hb, hb'⟩ := has t ht
    exact Finset.mem_biUnion.mpr ⟨anchor t, ha, Finset.mem_biUnion.mpr
      ⟨b, hb, Finset.mem_filter.mpr ⟨ht, rfl, hb'⟩⟩⟩
  calc
    R.card ≤ (A.biUnion (fun a => (P a).biUnion (F a))).card := Finset.card_le_card cover
    _ ≤ ∑ a∈A, ((P a).biUnion (F a)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a∈A, m := by
      apply Finset.sum_le_sum
      intro a ha
      calc
        ((P a).biUnion (F a)).card ≤ ∑ b∈P a, (F a b).card := Finset.card_biUnion_le
        _ ≤ ∑ _b∈P a, 1 := Finset.sum_le_sum (fun b _ => hF a b)
        _ = (P a).card := by simp
        _ ≤ m := cap a ha
    _ = _ := by simp

/-- If a line already has three specified points, the line through any two of
them determines its third point. -/
theorem third_unique (T : Finset ℝ²) {y z z' w : ℝ²}
    (hyw : y ≠ w) (hw : w ∈ line[ℝ,y,z]) (hw' : w ∈ line[ℝ,y,z'])
    (hz'T : z' ∈ T) (hz'y : z' ≠ y) (hz'w : z' ≠ w)
    (hthree : T.filter (fun p => p ∈ line[ℝ,y,z]) = {y, z, w}) :
    z = z' := by
  have eq := (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ y z) hw hyw).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ y z') hw' hyw)
  have hz'L : z' ∈ line[ℝ,y,z] := eq.symm ▸ (right_mem_affineSpan_pair ℝ y z')
  have hz' : z' ∈ ({y, z, w} : Finset ℝ²) := hthree ▸ Finset.mem_filter.mpr ⟨hz'T, hz'L⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
  rcases hz' with h | h | h
  · exact (hz'y h).elim
  · exact h.symm
  · exact (hz'w h).elim

/-- The cardinality of a finite pencil section agrees with the occupancy
predicate for a line through two distinct members. -/
theorem occupancy_iff (T : Finset ℝ²) {y z : ℝ²} (hy : y ∈ T) (hz : z ∈ T) (hne : y ≠ z) (k : ℕ) :
    line[ℝ,y,z] ∈ linesWithPointsFor k (T : Set ℝ²) ↔
      (T.filter (fun p => p ∈ line[ℝ,y,z])).card = k := by
  have he : ((T.filter (fun p => p ∈ line[ℝ,y,z]) : Finset ℝ²) : Set ℝ²) =
      (line[ℝ,y,z] : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact ⟨fun h => h.2, fun h => ⟨⟨y, hy, z, hz, hne, rfl⟩, h⟩⟩

/-- A non-four-point tip line is ordinary or has a unique third member. -/
theorem ordinary_or_third (T : Finset ℝ²) {y z : ℝ²} (hy : y ∈ T) (hz : z ∈ T) (hne : y ≠ z)
    (small : (T.filter (fun p => p ∈ line[ℝ,y,z])).card ≤ 4)
    (not4 : ¬ (line[ℝ,y,z] ∈ linesWithPointsFor 4 (T : Set ℝ²))) :
    line[ℝ,y,z] ∈ linesWithPointsFor 2 (T : Set ℝ²) ∨
      ∃ w ∈ T, y ≠ w ∧ z ≠ w ∧ w ∈ line[ℝ,y,z] ∧
        T.filter (fun p => p ∈ line[ℝ,y,z]) = {y, z, w} := by
  classical
  let I := T.filter (fun p => p ∈ line[ℝ,y,z])
  have hyI : y ∈ I := Finset.mem_filter.mpr ⟨hy, left_mem_affineSpan_pair ℝ y z⟩
  have hzI : z ∈ I := Finset.mem_filter.mpr ⟨hz, right_mem_affineSpan_pair ℝ y z⟩
  have htwo : 2 ≤ I.card := Finset.one_lt_card.mpr ⟨y, hyI, z, hzI, hne⟩
  have hnot4 : I.card ≠ 4 := fun e => not4 ((occupancy_iff T hy hz hne 4).mpr e)
  have hsmall : I.card ≤ 4 := small
  rcases (show I.card = 2 ∨ I.card = 3 by omega) with h | h
  · exact Or.inl ((occupancy_iff T hy hz hne 2).mpr h)
  · right
    have exists_w : ∃ w∈I, w ≠ y ∧ w ≠ z := by
      by_contra! hw
      have hsub : I ⊆ ({y, z} : Finset ℝ²) := by
        intro w hwI
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hy : w = y
        · exact Or.inl hy
        · exact Or.inr (hw w hwI hy)
      have hc := Finset.card_le_card hsub
      have hpair : ({y, z} : Finset ℝ²).card = 2 := by simp [hne]
      omega
    obtain ⟨w, hw, hwy, hwz⟩ := exists_w
    have hsub : ({y, z, w} : Finset ℝ²) ⊆ I := by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact hyI
      · exact hzI
      · exact hw
    have eq := Finset.eq_of_subset_of_card_le hsub (by rw [h]; simp [hne, hwy.symm, hwz.symm])
    exact ⟨w, (Finset.mem_filter.mp hw).1, hwy.symm, hwz.symm, (Finset.mem_filter.mp hw).2, eq.symm⟩

/-- Each fixed point conflicts with at most sixteen times the base size
other points. -/
theorem collision_row (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (p : ℝ²)
    (cap : ∀ a b : ℝ², (T.filter (fun q => q ∈ line[ℝ,a,b])).card ≤ 4)
    (size : (W p).card = 4)
    (cover : ∀ q ∈ T \ B, ∀ a ∈ W q, ∃ b ∈ B, q ∈ line[ℝ,a,b]) :
    ((T \ B).filter (fun q => ¬ Disjoint (W p) (W q))).card ≤ 16 * B.card := by
  classical
  let pencil (a : ℝ²) := B.biUnion (fun b => T.filter (fun q => q ∈ line[ℝ,a,b]))
  have hpencil (a : ℝ²) : (pencil a).card ≤ B.card * 4 := by
    calc
      _ ≤ ∑ b∈B, (T.filter (fun q => q ∈ line[ℝ,a,b])).card := Finset.card_biUnion_le
      _ ≤ ∑ _b∈B, 4 := Finset.sum_le_sum (fun b _ => cap a b)
      _ = _ := by simp
  have hsub : (T \ B).filter (fun q => ¬ Disjoint (W p) (W q)) ⊆ (W p).biUnion pencil := by
    intro q hq
    obtain ⟨hq, hd⟩ := Finset.mem_filter.mp hq
    obtain ⟨a, ha, hqa⟩ := Finset.not_disjoint_iff.mp hd
    obtain ⟨b, hb, hl⟩ := cover q hq a hqa
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr
      ⟨b, hb, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, hl⟩⟩⟩
  calc
    _ ≤ ((W p).biUnion pencil).card := Finset.card_le_card hsub
    _ ≤ ∑ a∈W p, (pencil a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a∈W p, B.card * 4 := Finset.sum_le_sum (fun a _ => hpencil a)
    _ = _ := by simp [size]; ring


/-- On one spine, the thin tip pairs that cannot be put in the ordinary or
disjoint three-point classes have a linear witness charge per anchor. -/
theorem page_decomposition (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (v x : ℝ²)
    (hv : v ∈ T \ B) (hx : x ∈ T \ B)
    (cap : ∀ a b : ℝ², (T.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4)
    (size : ∀ p ∈ T \ B, (W p).card = 4)
    (cover : ∀ q ∈ T \ B, ∀ a ∈ W q, ∃ b ∈ B, q ∈ line[ℝ,a,b])
    (E : Finset (ℝ² × ℝ²))
    (hE : ∀ yz∈E, yz.1 ∈ T \ B ∧ yz.2 ∈ T \ B ∧ Disjoint (W yz.1) (W yz.2)) :
    (E.filter (fun yz => ¬ line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤
    (E.filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 2 (T : Set ℝ²))).card +
    (E.filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 3 (T : Set ℝ²) ∧
      ∃ w ∈ T \ B, w ∈ line[ℝ,yz.1,yz.2] ∧ yz.1 ≠ w ∧ yz.2 ≠ w ∧
        Disjoint (W v) (W w) ∧ Disjoint (W x) (W w) ∧
        Disjoint (W yz.1) (W w) ∧ Disjoint (W yz.2) (W w))).card +
    (T \ B).card * (65 * B.card) := by
  classical
  let V := T \ B
  let R := E.filter (fun yz => ¬ line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let O := E.filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 2 (T : Set ℝ²))
  let G := E.filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 3 (T : Set ℝ²) ∧
      ∃ w ∈ V, w ∈ line[ℝ,yz.1,yz.2] ∧ yz.1 ≠ w ∧ yz.2 ≠ w ∧
        Disjoint (W v) (W w) ∧ Disjoint (W x) (W w) ∧
        Disjoint (W yz.1) (W w) ∧ Disjoint (W yz.2) (W w))
  let third (yz : ℝ² × ℝ²) (w : ℝ²) :=
    yz.1 ≠ w ∧ yz.2 ≠ w ∧ w ∈ line[ℝ,yz.1,yz.2] ∧
      T.filter (fun p => p ∈ line[ℝ,yz.1,yz.2]) = {yz.1, yz.2, w}
  let D (p : ℝ²) := V.filter (fun q => ¬ Disjoint (W p) (W q))
  let F (P : ℝ² × ℝ² → Finset ℝ²) :=
    R.filter (fun t => ∃ w ∈ P t, third t w)
  let FB := F (fun _ => B)
  let FV := F (fun _ => D v)
  let FX := F (fun _ => D x)
  let FY := F (fun t => D t.1)
  let FZ := F (fun t => D t.2)
  have hne (t : ℝ² × ℝ²) (ht : t ∈ E) : t.1 ≠ t.2 := by
    intro h
    have hd : Disjoint (W t.1) (W t.1) := h.symm ▸ (hE t ht).2.2
    have h0 : (W t.1).card = 0 := Finset.card_eq_zero.mpr ((Finset.disjoint_self_iff_empty (W t.1)).mp hd)
    have hs := size t.1 (hE t ht).1
    omega
  have turn {y z w : ℝ²} (h : third (y, z) w) : third (z, y) w := by
    obtain ⟨hy, hz, hL, he⟩ := h
    refine ⟨hz, hy, ?_, ?_⟩
    · simpa only [Set.pair_comm z y] using hL
    · simpa only [Set.pair_comm z y, Finset.insert_comm z y] using he
  have uniqFirst (t : ℝ² × ℝ²) (ht : t ∈ R) (u : ℝ² × ℝ²) (hu : u ∈ R)
      (he : t.1 = u.1) (w : ℝ²) (hw : third t w) (hw' : third u w) : t = u := by
    rcases t with ⟨y, z⟩
    rcases u with ⟨y', z'⟩
    change y = y' at he
    subst y'
    have hzt := (Finset.mem_sdiff.mp (hE _ (Finset.mem_filter.mp hu).1).2.1).1
    refine Prod.ext rfl (third_unique T hw.1 hw.2.2.1 hw'.2.2.1 hzt ?_ hw'.2.1 hw.2.2.2)
    exact (hne _ (Finset.mem_filter.mp hu).1).symm
  have uniqSecond (t : ℝ² × ℝ²) (ht : t ∈ R) (u : ℝ² × ℝ²) (hu : u ∈ R)
      (he : t.2 = u.2) (w : ℝ²) (hw : third t w) (hw' : third u w) : t = u := by
    rcases t with ⟨y, z⟩
    rcases u with ⟨y', z'⟩
    change z = z' at he
    subst z'
    have ht' := turn hw
    have hu' := turn hw'
    have hyt := (Finset.mem_sdiff.mp (hE _ (Finset.mem_filter.mp hu).1).1).1
    exact Prod.ext (third_unique T ht'.1 ht'.2.2.1 hu'.2.2.1 hyt
      (hne _ (Finset.mem_filter.mp hu).1) hu'.2.1 ht'.2.2.2) rfl
  have hD (p : ℝ²) (hp : p ∈ V) : (D p).card ≤ 16 * B.card :=
    collision_row T B W p cap (size p hp) cover
  have chargeFirst (P : ℝ² → Finset ℝ²) (m : ℕ) (hP : ∀ y∈V, (P y).card ≤ m) :
      (F (fun t => P t.1)).card ≤ V.card * m := by
    apply card_by_anchors (F (fun t => P t.1)) V P Prod.fst third m
    · intro t ht
      obtain ⟨ht, hw⟩ := Finset.mem_filter.mp ht
      exact ⟨(hE t (Finset.mem_filter.mp ht).1).1, hw⟩
    · intro t ht u hu h w hw hw'
      exact uniqFirst t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1 h w hw hw'
    · exact hP
  have hFB : FB.card ≤ V.card * B.card := chargeFirst (fun _ => B) _ (fun _ _ => le_rfl)
  have hFV : FV.card ≤ V.card * (16 * B.card) := chargeFirst (fun _ => D v) _ (fun _ _ => hD v hv)
  have hFX : FX.card ≤ V.card * (16 * B.card) := chargeFirst (fun _ => D x) _ (fun _ _ => hD x hx)
  have hFY : FY.card ≤ V.card * (16 * B.card) := chargeFirst D _ hD
  have hFZ : FZ.card ≤ V.card * (16 * B.card) := by
    apply card_by_anchors FZ V D Prod.snd third
    · intro t ht
      obtain ⟨ht, hw⟩ := Finset.mem_filter.mp ht
      exact ⟨(hE t (Finset.mem_filter.mp ht).1).2.1, hw⟩
    · intro t ht u hu h w hw hw'
      exact uniqSecond t (Finset.mem_filter.mp ht).1 u (Finset.mem_filter.mp hu).1 h w hw hw'
    · exact hD
  let Fbad := (((FB ∪ FV) ∪ FX) ∪ FY) ∪ FZ
  have hcov : R ⊆ (O ∪ G) ∪ Fbad := by
    intro t ht
    obtain ⟨htE, hn4⟩ := Finset.mem_filter.mp ht
    obtain ⟨hy, hz, _⟩ := hE t htE
    have hyT := (Finset.mem_sdiff.mp hy).1
    have hzT := (Finset.mem_sdiff.mp hz).1
    have hne' := hne t htE
    rcases ordinary_or_third T hyT hzT hne' (cap _ _) hn4 with ho | ⟨w, hw, hyw, hzw, hl, he⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htE, ho⟩))
    have hwthird : third t w := ⟨hyw, hzw, hl, he⟩
    by_cases hwB : w ∈ B
    · have hf : t ∈ FB := Finset.mem_filter.mpr ⟨ht, w, hwB, hwthird⟩
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ hf))))
    have hwV : w ∈ V := Finset.mem_sdiff.mpr ⟨hw, hwB⟩
    by_cases hvw : Disjoint (W v) (W w)
    · by_cases hxw : Disjoint (W x) (W w)
      · by_cases hyw' : Disjoint (W t.1) (W w)
        · by_cases hzw' : Disjoint (W t.2) (W w)
          · have h3 : line[ℝ,t.1,t.2] ∈ linesWithPointsFor 3 (T : Set ℝ²) :=
              (occupancy_iff T hyT hzT hne' 3).mpr (by rw [he]; simp [hne', hyw, hzw])
            have hg : t ∈ G := Finset.mem_filter.mpr
              ⟨htE, h3, w, hwV, hl, hyw, hzw, hvw, hxw, hyw', hzw'⟩
            exact Finset.mem_union_left _ (Finset.mem_union_right _ hg)
          · have hf : t ∈ FZ := Finset.mem_filter.mpr
              ⟨ht, w, Finset.mem_filter.mpr ⟨hwV, hzw'⟩, hwthird⟩
            exact Finset.mem_union_right _ (Finset.mem_union_right _ hf)
        · have hf : t ∈ FY := Finset.mem_filter.mpr
            ⟨ht, w, Finset.mem_filter.mpr ⟨hwV, hyw'⟩, hwthird⟩
          exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hf))
      · have hf : t ∈ FX := Finset.mem_filter.mpr
          ⟨ht, w, Finset.mem_filter.mpr ⟨hwV, hxw⟩, hwthird⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ hf)))
    · have hf : t ∈ FV := Finset.mem_filter.mpr
        ⟨ht, w, Finset.mem_filter.mpr ⟨hwV, hvw⟩, hwthird⟩
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hf))))
  change R.card ≤ O.card + G.card + V.card * (65 * B.card)
  have hbad : Fbad.card ≤ FB.card + FV.card + FX.card + FY.card + FZ.card := by
    have h1 := Finset.card_union_le FB FV
    have h2 := Finset.card_union_le (FB ∪ FV) FX
    have h3 := Finset.card_union_le ((FB ∪ FV) ∪ FX) FY
    have h4 := Finset.card_union_le (((FB ∪ FV) ∪ FX) ∪ FY) FZ
    dsimp only [Fbad]
    omega
  have h := Finset.card_le_card hcov
  have hmain := Finset.card_union_le (O ∪ G) Fbad
  have hor := Finset.card_union_le O G
  rw [show V.card * (65 * B.card) = (V.card * B.card) + 4 * (V.card * (16 * B.card)) by ring]
  omega


def H1 : Prop := ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        let V := T \ B
        let L (v x : ℝ²) := V.filter (fun y => {v,x,y} ∈ Δ)
        let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
        c^2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 2 (T : Set ℝ²))).card) ≤ T.card^4

def H2 : Prop := ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        let V := T \ B
        let L (v x : ℝ²) := V.filter (fun y => {v,x,y} ∈ Δ)
        let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
        c^2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 3 (T : Set ℝ²) ∧
          ∃ w ∈ V, w ∈ line[ℝ,yz.1,yz.2] ∧ yz.1 ≠ w ∧ yz.2 ≠ w ∧
            Disjoint (W v) (W w) ∧ Disjoint (W x) (W w) ∧
            Disjoint (W yz.1) (W w) ∧ Disjoint (W yz.2) (W w))).card) ≤ T.card^4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 c C hc
  obtain ⟨Ko, No, ho⟩ := h1 (2 * c) C (by omega)
  obtain ⟨Kg, Ng, hg⟩ := h2 (2 * c) C (by omega)
  let m := 260 * c ^ 2
  refine ⟨max Ko Kg, max (m ^ 2 * C + 1) (max No Ng), ?_⟩
  intro T B hN hcap hmel hBT hsize hord W hW
  let V := T \ B
  let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
    ¬ Collinear ℝ (s : Set ℝ²) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
        p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
  let L (v x : ℝ²) := V.filter (fun y => {v, x, y} ∈ Δ)
  let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
  let F₀ (v x : ℝ²) :=
    ((E v x).filter (fun yz => ¬ line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card
  let F₁ (v x : ℝ²) := ((E v x).filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 2 (T : Set ℝ²))).card
  let F₂ (v x : ℝ²) := ((E v x).filter (fun yz => line[ℝ,yz.1,yz.2] ∈ linesWithPointsFor 3 (T : Set ℝ²) ∧
          ∃ w ∈ V, w ∈ line[ℝ,yz.1,yz.2] ∧ yz.1 ≠ w ∧ yz.2 ≠ w ∧
            Disjoint (W v) (W w) ∧ Disjoint (W x) (W w) ∧
            Disjoint (W yz.1) (W w) ∧ Disjoint (W yz.2) (W w))).card
  let A₀ := ∑ v∈V, ∑ x∈V, F₀ v x
  let A₁ := ∑ v∈V, ∑ x∈V, F₁ v x
  let A₂ := ∑ v∈V, ∑ x∈V, F₂ v x
  have ho' := (Nat.mul_le_mul_right T.card (le_max_left Ko Kg)).trans_lt hord
  have hg' := (Nat.mul_le_mul_right T.card (le_max_right Ko Kg)).trans_lt hord
  have hN₁ : No ≤ T.card := (le_max_left No Ng).trans ((le_max_right _ _).trans hN)
  have hN₂ : Ng ≤ T.card := (le_max_right No Ng).trans ((le_max_right _ _).trans hN)
  have h₁ : (2 * c)^2 * A₁ ≤ T.card^4 := ho T B hN₁ hcap hmel hBT hsize ho' W hW
  have h₂ : (2 * c)^2 * A₂ ≤ T.card^4 := hg T B hN₂ hcap hmel hBT hsize hg' W hW
  have carry : ∀ q∈V, ∀ a∈W q, ∃ b∈B, q ∈ line[ℝ,a,b] := by
    intro q hq a ha
    obtain ⟨s, hs, t, ht, u, hu, w, hw, eq, _, _, _, left, right⟩ := (hW q hq).2
    rw [eq] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨t, ht, left⟩
    · exact ⟨s, hs, by simpa only [Set.pair_comm a s] using left⟩
    · exact ⟨w, hw, right⟩
    · exact ⟨u, hu, by simpa only [Set.pair_comm a u] using right⟩
  have hE (v x : ℝ²) (t : ℝ² × ℝ²) (ht : t ∈ E v x) :
      t.1 ∈ V ∧ t.2 ∈ V ∧ Disjoint (W t.1) (W t.2) := by
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp ht
    obtain ⟨hy, hz⟩ := Finset.mem_product.mp hm
    exact ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hz).1, hd⟩
  have per (v : ℝ²) (hv : v ∈ V) (x : ℝ²) (hx : x ∈ V) :
      F₀ v x ≤ F₁ v x + F₂ v x + V.card * (65 * B.card) :=
    page_decomposition T B W v x hv hx (OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1.line_cap T hcap)
      (fun p hp => (hW p hp).1) carry (E v x) (hE v x)
  have hA : A₀ ≤ A₁ + A₂ + V.card ^ 2 * (V.card * (65 * B.card)) := by
    calc
      A₀ ≤ ∑ v∈V, ∑ x∈V, (F₁ v x + F₂ v x + V.card * (65 * B.card)) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun x hx => per v hv x hx))
      _ = _ := by
        simp only [A₁, A₂, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
        ring
  have hV : V.card ≤ T.card := Finset.card_le_card Finset.sdiff_subset
  have large : m^2 * C < T.card := (le_max_left _ _).trans hN
  have small : m * B.card ≤ T.card := by
    by_contra! tooLarge
    have lower := Nat.pow_le_pow_left tooLarge.le 2
    have upper := Nat.mul_le_mul_left (m^2) hsize
    have strict := Nat.mul_lt_mul_of_pos_right large (Nat.zero_lt_of_lt large)
    nlinarith only [lower, upper, strict]
  have herr : (2*c)^2 * (V.card ^ 2 * (V.card * (65 * B.card))) ≤ T.card^4 := by
    calc
      _ = V.card^3 * (m * B.card) := by dsimp only [m]; ring
      _ ≤ T.card^3 * T.card := Nat.mul_le_mul (Nat.pow_le_pow_left hV 3) small
      _ = _ := by ring
  have hbounded : 4 * (c^2 * A₀) ≤ 4 * T.card^4 := by
    calc
      _ = (2*c)^2 * A₀ := by ring
      _ ≤ (2*c)^2 * (A₁ + A₂ + V.card ^ 2 * (V.card * (65 * B.card))) :=
        Nat.mul_le_mul_left _ hA
      _ = (2*c)^2 * A₁ + (2*c)^2 * A₂ + (2*c)^2 * (V.card ^ 2 * (V.card * (65 * B.card))) :=
        by ring
      _ ≤ T.card^4 + T.card^4 + T.card^4 := Nat.add_le_add (Nat.add_le_add h₁ h₂) herr
      _ ≤ _ := by omega
  exact Nat.le_of_mul_le_mul_left hbounded (by decide)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1
