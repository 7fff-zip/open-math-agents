import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1

/-! Localizing four-point lines by three parallel cuts. -/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical

-- Project injectively and divide the projection order into equal-size blocks.
-- Lines with two points in one block can be charged to a pair in that block.
-- Pigeonholing the remaining lines fixes four ordered blocks and hence three cuts.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ,
    ∀ (U : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)), M ≤ U.card →
      ε * (U.card : ℝ) ^ 2 ≤ (F.card : ℝ) →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
      ∃ (f : ℝ² →ₗ[ℝ] ℝ) (a b c : ℝ) (P : Finset (ℝ² × ℝ²)),
        δ * (U.card : ℝ) ^ 2 ≤ (P.card : ℝ) ∧
        ∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U ∧ f p.1 < a ∧ c < f p.2 ∧
          ∃ v ∈ U, ∃ w ∈ U, a < f v ∧ f v < b ∧ b < f w ∧ f w < c ∧
            v ∈ line[ℝ, p.1, p.2] ∧ w ∈ line[ℝ, p.1, p.2]

-- The geometric question is now about segments across three parallel cuts.
-- Both internal witnesses lie strictly between the endpoints, in prescribed slabs.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ U : Finset ℝ², N ≤ U.card →
    NonCollinearFor 5 (U : Set ℝ²) →
    ∀ (f : ℝ² →ₗ[ℝ] ℝ) (a b c : ℝ) (P : Finset (ℝ² × ℝ²)),
      (∀ p ∈ P, p.1 ∈ U ∧ p.2 ∈ U ∧ f p.1 < a ∧ c < f p.2 ∧
        ∃ v ∈ U, ∃ w ∈ U, a < f v ∧ f v < b ∧ b < f w ∧ f w < c ∧
          v ∈ line[ℝ, p.1, p.2] ∧ w ∈ line[ℝ, p.1, p.2]) →
      (P.card : ℝ) < δ * (U.card : ℝ) ^ 2

-- Summing the local degrees counts each four-point line at most four times.
lemma dense_lines :
  ∀ (η : ℝ) (U W : Finset ℝ²), 0 < η → W ⊆ U →
    η * U.card ≤ (W.card : ℝ) →
    (∀ v ∈ W, ∃ S : Finset (AffineSubspace ℝ ℝ²), η * U.card ≤ (S.card : ℝ) ∧
      ∀ L ∈ S, v ∈ L ∧ L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    ∃ F : Finset (AffineSubspace ℝ ℝ²),
      (η ^ 2 / 4) * (U.card : ℝ) ^ 2 ≤ (F.card : ℝ) ∧
      ∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  intro η U W hη hWU hdense hdegrees
  let F := (OMA.R_Erdos101_erdos_101_R5.four_lines_finite U).toFinset
  have hmem (L) : L ∈ F ↔ L ∈ linesWithPointsFor 4 (U : Set ℝ²) := Set.Finite.mem_toFinset _
  refine ⟨F, ?_, fun L hL => (hmem L).mp hL⟩
  have hdeg (p) (hp : p ∈ W) : η * U.card ≤ ((F.filter (fun L => p ∈ L)).card : ℝ) := by
    obtain ⟨S, hs, hS⟩ := hdegrees p hp
    apply hs.trans
    exact_mod_cast Finset.card_le_card (show S ⊆ F.filter (fun L => p ∈ L) from
      fun L hL => Finset.mem_filter.mpr ⟨(hmem L).mpr (hS L hL).2, (hS L hL).1⟩)
  have hsum : (∑ p ∈ W, (F.filter (fun L => p ∈ L)).card) ≤ F.card * 4 := by
    calc
      _ = ∑ L ∈ F, (W.filter (fun p => p ∈ L)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun p L => p ∈ L)
      _ ≤ ∑ _L ∈ F, 4 := Finset.sum_le_sum fun L hL =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hWU)).trans
          (OMA.R_Erdos101_erdos_101_R5.four_points ((hmem L).mp hL)).le
      _ = _ := by simp
  have htotal : (W.card : ℝ) * (η * U.card) ≤ (F.card : ℝ) * 4 := by
    calc
      _ = ∑ _p ∈ W, η * U.card := by simp
      _ ≤ _ := Finset.sum_le_sum hdeg
      _ ≤ _ := by exact_mod_cast hsum
  have hprod := mul_le_mul_of_nonneg_right hdense (show 0 ≤ η * (U.card : ℝ) by positivity)
  nlinarith only [hprod, htotal]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1.H2 := by
  intro localize sparse η hη
  obtain ⟨δ, hδ, M, hM⟩ := localize (η ^ 2 / 4) (by positivity)
  obtain ⟨N, hN⟩ := sparse δ hδ
  refine ⟨max M N, ?_⟩
  intro U W hsize hWU hfree X Y Z _ _ _ _ _ _ _ _ _ _ hdeg
  by_contra! hdense
  obtain ⟨F, hmany, hfour⟩ := dense_lines η U W hη hWU hdense hdeg
  obtain ⟨f, a, b, c, P, hlarge, hwitness⟩ :=
    hM U F ((le_max_left _ _).trans hsize) hmany hfour
  exact (hN U ((le_max_right _ _).trans hsize) hfree f a b c P hwitness).not_ge hlarge

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R2
