import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2

/-!
# Reduction of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R1.H3.R2.H2

For any counterexample family `A` with `T.card ^ 2 ≤ 4 * s * A.card` and `∀ L ∈ A, L ∈ L₄(T) ∧ ∀ b ∈ B, b ∉ L`:
1. `4 ≤ s` (closing `s = 1, 2, 3` unconditionally via `12 * A.card ≤ T.card * (T.card - 1) < T.card ^ 2`).
2. Every `L ∈ A` lies in `linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)` (since `L` avoids `B`),
   giving `3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1))`.
3. Combining Melchior's premise on `T` with `B.card * T.card = o(T.card ^ 2)` (for `64 * s ^ 2 * C + 1 ≤ T.card`)
   yields `T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard`.
4. Splits on `B.card ^ 2 ≤ 4 * T.card` (`H1`, `4 ≤ s`) vs `4 * T.card < B.card ^ 2 ≤ C * T.card` (`H2`, `4 ≤ s`, `5 ≤ C`).
-/

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R1.H3.R2.H2.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R1.H3.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1

open EuclideanGeometry
open scoped Classical

private lemma linesWithPointsFor_finite (k : ℕ) (T : Finset ℝ²) :
    (linesWithPointsFor k (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma linesWithPointsFor_filter_card {k : ℕ} {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = k := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_eq_of_mem_mem {p q x y : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hpq : p ≠ q) (hL : line[ℝ, p, q] = L)
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hdir_le : (line[ℝ, x, y]).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin2 : Module.finrank ℝ L.direction = 1 := by
    rw [← hL, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨x, left_mem_affineSpan_pair ℝ x y, hx⟩

private lemma twelve_mul_four_le (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * (U.card - 1) := by
  have hfin := linesWithPointsFor_finite 4 U
  let Ls := hfin.toFinset
  have hncard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = Ls.card := by
    rw [← Set.ncard_coe_finset]; simp [Ls]
  have hoff : U.offDiag.card = U.card * (U.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hncard, ← hoff]
  have hbi : (Ls.biUnion (fun L => (U.filter (fun p => p ∈ L)).offDiag)) ⊆ U.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨L, _, hmem⟩
    rw [Finset.mem_offDiag] at hmem ⊢
    exact ⟨(Finset.mem_filter.mp hmem.1).1, (Finset.mem_filter.mp hmem.2.1).1, hmem.2.2⟩
  have hdisj : (Ls : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (U.filter (fun p => p ∈ L)).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    rcases (hfin.mem_toFinset.mp hL₁).1 with ⟨p₁, _, q₁, _, hpq₁, he₁⟩
    rcases (hfin.mem_toFinset.mp hL₂).1 with ⟨p₂, _, q₂, _, hpq₂, he₂⟩
    have e1 := line_eq_of_mem_mem hpq₁ he₁ h1.2.2
      (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h1.2.1).2
    have e2 := line_eq_of_mem_mem hpq₂ he₂ h1.2.2
      (Finset.mem_filter.mp h2.1).2 (Finset.mem_filter.mp h2.2.1).2
    exact hne (e1.symm.trans e2)
  have hcard : (Ls.biUnion (fun L => (U.filter (fun p => p ∈ L)).offDiag)).card = 12 * Ls.card := by
    rw [Finset.card_biUnion hdisj]
    have h12 : ∀ L ∈ Ls, ((U.filter (fun p => p ∈ L)).offDiag).card = 12 := by
      intro L hL
      rw [Finset.offDiag_card, linesWithPointsFor_filter_card (hfin.mem_toFinset.mp hL)]
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← hcard]
  exact Finset.card_le_card hbi

private lemma mem_four_sdiff_of_avoid_B {T B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (havoid : ∀ b ∈ B, b ∉ L) :
    L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) := by
  rcases hL.1 with ⟨p, hpT, q, hqT, hpq, he⟩
  have hpL : p ∈ L := he ▸ left_mem_affineSpan_pair ℝ p q
  have hqL : q ∈ L := he ▸ right_mem_affineSpan_pair ℝ p q
  have hpU : p ∈ T \ B := Finset.mem_sdiff.mpr ⟨hpT, fun h => havoid p h hpL⟩
  have hqU : q ∈ T \ B := Finset.mem_sdiff.mpr ⟨hqT, fun h => havoid q h hqL⟩
  refine ⟨⟨p, hpU, q, hqU, hpq, he⟩, ?_⟩
  have hfeq : (T \ B).filter (fun x => x ∈ L) = T.filter (fun x => x ∈ L) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨hxT, _⟩, hxL⟩ => ⟨hxT, hxL⟩, fun ⟨hxT, hxL⟩ => ⟨⟨hxT, fun h => havoid x h hxL⟩, hxL⟩⟩
  have hset : ((L : Set ℝ²) ∩ ((T \ B : Finset ℝ²) : Set ℝ²)) =
      (((T \ B).filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [hset, Set.ncard_coe_finset, hfeq, linesWithPointsFor_filter_card hL]

private lemma ordinary_lines_sdiff_bound {s C : ℕ} {T B : Finset ℝ²}
    (hBC : B.card ^ 2 ≤ C * T.card)
    (hTbig : 64 * s ^ 2 * C + 1 ≤ T.card)
    (h2T : T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard) :
    T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
  let V := T \ B
  have hfinT := linesWithPointsFor_finite 2 T
  have hfinV := linesWithPointsFor_finite 2 V
  let L2T := hfinT.toFinset
  let L2V := hfinV.toFinset
  let LB := (B ×ˢ T).image (fun xy => line[ℝ, xy.1, xy.2])
  have hsub : L2T ⊆ L2V ∪ LB := by
    intro L hL
    have hL2 := hfinT.mem_toFinset.mp hL
    rcases hL2.1 with ⟨p, hpT, q, hqT, hpq, he⟩
    have hpL : p ∈ L := he ▸ left_mem_affineSpan_pair ℝ p q
    have hqL : q ∈ L := he ▸ right_mem_affineSpan_pair ℝ p q
    rw [Finset.mem_union]
    by_cases hpB : p ∈ B
    · right
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpB, hqT⟩, he⟩
    · by_cases hqB : q ∈ B
      · right
        refine Finset.mem_image.mpr ⟨(q, p), Finset.mem_product.mpr ⟨hqB, hpT⟩, ?_⟩
        rw [Set.pair_comm] at he; exact he
      · left
        rw [hfinV.mem_toFinset]
        have hpV : p ∈ V := Finset.mem_sdiff.mpr ⟨hpT, hpB⟩
        have hqV : q ∈ V := Finset.mem_sdiff.mpr ⟨hqT, hqB⟩
        refine ⟨⟨p, hpV, q, hqV, hpq, he⟩, ?_⟩
        have hTcard : (T.filter (fun x => x ∈ L)).card = 2 := linesWithPointsFor_filter_card hL2
        have hpair : ({p, q} : Finset ℝ²) ⊆ T.filter (fun x => x ∈ L) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hpT, hpL⟩
          · exact Finset.mem_filter.mpr ⟨hqT, hqL⟩
        have heq_T : T.filter (fun x => x ∈ L) = {p, q} :=
          (Finset.eq_of_subset_of_card_le hpair (by simp [hpq, hTcard])).symm
        have heq_V : V.filter (fun x => x ∈ L) = {p, q} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxV, hxL⟩
            have hxT : x ∈ T.filter (fun y => y ∈ L) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxV).1, hxL⟩
            rw [heq_T, Finset.mem_insert, Finset.mem_singleton] at hxT
            exact hxT
          · rintro (rfl | rfl)
            · exact ⟨hpV, hpL⟩
            · exact ⟨hqV, hqL⟩
        have hset : ((L : Set ℝ²) ∩ (V : Set ℝ²)) = ((V.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
          ext x; simp [and_comm]
        rw [hset, Set.ncard_coe_finset, heq_V, Finset.card_pair hpq]
  have hncT : (linesWithPointsFor 2 (T : Set ℝ²)).ncard = L2T.card := by
    rw [← Set.ncard_coe_finset]; simp [L2T]
  have hncV : (linesWithPointsFor 2 (V : Set ℝ²)).ncard = L2V.card := by
    rw [← Set.ncard_coe_finset]; simp [L2V]
  have hLB : LB.card ≤ B.card * T.card :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  have hle : L2T.card ≤ L2V.card + B.card * T.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le L2V LB).trans (Nat.add_le_add_left hLB _))
  have hBT_lt : 8 * s * B.card < T.card := by
    have hsq : (8 * s * B.card) ^ 2 < T.card ^ 2 := by
      calc (8 * s * B.card) ^ 2 = 64 * s ^ 2 * B.card ^ 2 := by ring
        _ ≤ 64 * s ^ 2 * (C * T.card) := Nat.mul_le_mul_left _ hBC
        _ = (64 * s ^ 2 * C) * T.card := by ring
        _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = T.card ^ 2 := by ring
    nlinarith
  have hprod_lt : 8 * s * (B.card * T.card) < T.card ^ 2 := by
    calc 8 * s * (B.card * T.card) = (8 * s * B.card) * T.card := by ring
      _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right hBT_lt (by omega)
      _ = T.card ^ 2 := by ring
  rw [hncT] at h2T
  rw [hncV]
  nlinarith

/-- Tight-anchor half (`B.card ^ 2 ≤ 4 * T.card`, `4 ≤ s`), with `A ⊆ L₄(T \ B)`,
`3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1))`, and Melchior bound in `T \ B`. -/
def H1 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 4 * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
      3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) →
      4 * s * A.card < T.card ^ 2

/-- Large-anchor half (`4 * T.card < B.card ^ 2 ≤ C * T.card`, `4 ≤ s`, `5 ≤ C`), with `A ⊆ L₄(T \ B)`,
`3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1))`, and Melchior bound in `T \ B`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → 5 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 4 * T.card < B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
      3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) →
      4 * s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2.H2 := by
  intro h1 h2 s C hs
  by_cases hs4 : 4 ≤ s
  · obtain ⟨N₁, hN₁⟩ := h1 s C hs4
    let M0 : ℕ := max 5 (64 * s ^ 2 * C + 1)
    have hprep : ∀ (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
        M0 ≤ T.card →
        (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
          (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
        B.card ^ 2 ≤ C * T.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
          ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        T.card ^ 2 ≤ 4 * s * A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
          ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) ∧
        T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard ∧
        3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) := by
      intro T B A hTM hmel hBC hA hge
      have hT5 : 5 ≤ T.card := le_trans (le_max_left _ _) hTM
      have hTbig : 64 * s ^ 2 * C + 1 ≤ T.card := le_trans (le_max_right _ _) hTM
      have hA_U : ∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
          ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1 :=
        fun L hL => ⟨mem_four_sdiff_of_avoid_B (hA L hL).1 (hA L hL).2.1, (hA L hL).2.1, (hA L hL).2.2⟩
      have hfinT := linesWithPointsFor_finite 4 T
      have hA_le_T : A.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
        have hncT : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = hfinT.toFinset.card := by
          rw [← Set.ncard_coe_finset]; simp
        rw [hncT]
        exact Finset.card_le_card (fun L hL => hfinT.mem_toFinset.mpr (hA L hL).1)
      have h2T : T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
        hge.trans (Nat.mul_le_mul_left (4 * s) (hA_le_T.trans (hmel hT5)))
      have h2V := ordinary_lines_sdiff_bound hBC hTbig h2T
      have hfinU := linesWithPointsFor_finite 4 (T \ B)
      have hA_le_U : A.card ≤ (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
        have hncU : (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard = hfinU.toFinset.card := by
          rw [← Set.ncard_coe_finset]; simp
        rw [hncU]
        exact Finset.card_le_card (fun L hL => hfinU.mem_toFinset.mpr (hA_U L hL).1)
      have h12 : 12 * A.card ≤ (T \ B).card * ((T \ B).card - 1) :=
        (Nat.mul_le_mul_left 12 hA_le_U).trans (twelve_mul_four_le (T \ B))
      have h3T : 3 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) := by
        have h1 : 3 * T.card ^ 2 ≤ s * (12 * A.card) := by nlinarith
        exact h1.trans (Nat.mul_le_mul_left s h12)
      exact ⟨hA_U, h2V, h3T⟩
    by_cases hC5 : 5 ≤ C
    · obtain ⟨N₂, hN₂⟩ := h2 s C hs4 hC5
      refine ⟨max (max N₁ N₂) M0, ?_⟩
      intro T B hT hnc hmel hBT hBC hgen hclos A hA
      by_contra hge
      have hge' : T.card ^ 2 ≤ 4 * s * A.card := by omega
      obtain ⟨hA_U, h2V, h3T⟩ := hprep T B A (le_trans (le_max_right _ _) hT) hmel hBC hA hge'
      by_cases hB4T : B.card ^ 2 ≤ 4 * T.card
      · have hlt := hN₁ T B (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
          hnc hBT hB4T hgen hclos A hA_U h2V h3T
        omega
      · have hlt := hN₂ T B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
          hnc hBT (by omega) hBC hgen hclos A hA_U h2V h3T
        omega
    · refine ⟨max N₁ M0, ?_⟩
      intro T B hT hnc hmel hBT hBC hgen hclos A hA
      by_contra hge
      have hge' : T.card ^ 2 ≤ 4 * s * A.card := by omega
      obtain ⟨hA_U, h2V, h3T⟩ := hprep T B A (le_trans (le_max_right _ _) hT) hmel hBC hA hge'
      have hB4T : B.card ^ 2 ≤ 4 * T.card :=
        hBC.trans (Nat.mul_le_mul_right T.card (by omega))
      have hlt := hN₁ T B (le_trans (le_max_left _ _) hT)
        hnc hBT hB4T hgen hclos A hA_U h2V h3T
      omega
  · refine ⟨5, ?_⟩
    intro T B hT _ _ _ _ _ _ A hA
    have hfinT := linesWithPointsFor_finite 4 T
    have hA_le_T : A.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
      have hncT : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = hfinT.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      rw [hncT]
      exact Finset.card_le_card (fun L hL => hfinT.mem_toFinset.mpr (hA L hL).1)
    have h12 : 12 * A.card ≤ T.card * (T.card - 1) :=
      (Nat.mul_le_mul_left 12 hA_le_T).trans (twelve_mul_four_le T)
    have hlt : T.card * (T.card - 1) < T.card ^ 2 := by
      have : T.card * (T.card - 1) + T.card = T.card ^ 2 := by
        have h1 : T.card * (T.card - 1) + T.card * 1 = T.card * ((T.card - 1) + 1) :=
          (Nat.mul_add _ _ _).symm
        rw [mul_one, Nat.sub_add_cancel (by omega), ← sq] at h1
        exact h1
      omega
    have hs3 : s ≤ 3 := by omega
    have h4s : 4 * s * A.card ≤ 12 * A.card := by nlinarith
    omega

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R1
