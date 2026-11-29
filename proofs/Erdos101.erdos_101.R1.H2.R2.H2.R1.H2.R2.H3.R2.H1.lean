import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R2.H3.R2.H1: hypothesis H1 of reduction
-- Erdos101.erdos_101.R1.H2.R2.H2.R1.H2.R2.H3.R2 (PR 69759).
-- Minimum-degree core. Aind X is the set of lines of A whose S-points all lie in X, and X is
-- valid when |A| + tau |X| <= |Aind X| + tau |S|. S is valid; take a valid X of least card.
-- Removing a point p of X with degree below tau in Aind X loses fewer than tau lines, so X minus p
-- would be valid and smaller. Each line of Aind X keeps its two spanning points and its four
-- S-points inside X, so it is still a four-point line of X.

namespace Desk2MinDegreeCore

open EuclideanGeometry
open scoped Classical

-- The minimal-valid-subset argument below is adapted from min_degree_core in
-- proofs/Erdos101.erdos_101.R1.H2.R4.H1.lean (Cameron Lyons), with a new potential and the
-- transfer of four-point lines from S to the core.

theorem lines_transfer {S S' : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} (hS' : S' ⊆ S)
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ S') :
    L ∈ linesWithPointsFor 4 (S' : Set ℝ²) := by
  obtain ⟨⟨p, hp, q, hq, hpq, hpqL⟩, hcard⟩ := hL
  have hpL : p ∈ L := by
    rw [← hpqL]
    exact mem_affineSpan ℝ (Set.mem_insert p {q})
  have hqL : q ∈ L := by
    rw [← hpqL]
    exact mem_affineSpan ℝ (Set.mem_insert_of_mem p rfl)
  have hp' : p ∈ S' := hsub (Finset.mem_filter.mpr ⟨hp, hpL⟩)
  have hq' : q ∈ S' := hsub (Finset.mem_filter.mpr ⟨hq, hqL⟩)
  have hset : (L : Set ℝ²) ∩ (S' : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
    ext x
    simp only [Set.mem_inter_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨hxL, hxS'⟩
      exact ⟨hxL, hS' hxS'⟩
    · rintro ⟨hxL, hxS⟩
      exact ⟨hxL, hsub (Finset.mem_filter.mpr ⟨hxS, hxL⟩)⟩
  refine ⟨⟨p, hp', q, hq', hpq, hpqL⟩, ?_⟩
  rw [hset]
  exact hcard

theorem core (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (τ : ℝ) (hτ : 0 < τ)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ S' ⊆ S, ∃ A' ⊆ A,
      (A.card : ℝ) ≤ (A'.card : ℝ) + τ * (S.card : ℝ) ∧
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
      (∀ p ∈ S', τ ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) := by
  let Aind (X : Finset ℝ²) : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => S.filter (fun p => p ∈ L) ⊆ X)
  let valid (X : Finset ℝ²) : Prop :=
    (A.card : ℝ) + τ * (X.card : ℝ) ≤ ((Aind X).card : ℝ) + τ * (S.card : ℝ)
  have hAindS : Aind S = A := by
    ext L
    simp only [Aind, Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact Finset.filter_subset _ S
  have hvalidS : valid S := by
    simp only [valid]
    rw [hAindS]
  let C := S.powerset.filter valid
  have hCne : C.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S, hvalidS⟩⟩
  obtain ⟨S', hS'C, hS'min⟩ := Finset.exists_min_image C Finset.card hCne
  obtain ⟨hS'pow, hS'valid⟩ := Finset.mem_filter.mp hS'C
  have hS'sub : S' ⊆ S := Finset.mem_powerset.mp hS'pow
  refine ⟨S', hS'sub, Aind S', Finset.filter_subset _ A, ?_, ?_, ?_⟩
  · have hnn : 0 ≤ τ * (S'.card : ℝ) := by positivity
    simp only [valid] at hS'valid
    linarith
  · intro L hL
    obtain ⟨hLA, hLsub⟩ := Finset.mem_filter.mp hL
    exact lines_transfer hS'sub (hA L hLA) hLsub
  · intro p hpS'
    by_contra hlt
    push Not at hlt
    let X := S'.erase p
    have hXsub : X ⊆ S := (Finset.erase_subset p S').trans hS'sub
    have hXcard_nat : X.card + 1 = S'.card := by
      have hpos : 0 < S'.card := Finset.card_pos.mpr ⟨p, hpS'⟩
      rw [Finset.card_erase_of_mem hpS']
      omega
    have hXcard_real : (X.card : ℝ) + 1 = (S'.card : ℝ) := by exact_mod_cast hXcard_nat
    have hsubA : Aind S' ⊆ Aind X ∪ (Aind S').filter (fun L => p ∈ L) := by
      intro L hL
      by_cases hpL : p ∈ L
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hpL⟩)
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hL).1, ?_⟩)
        intro q hq
        have hqS' : q ∈ S' := (Finset.mem_filter.mp hL).2 hq
        have hqL : q ∈ L := (Finset.mem_filter.mp hq).2
        have hqp : q ≠ p := fun heq => hpL (heq ▸ hqL)
        exact Finset.mem_erase.mpr ⟨hqp, hqS'⟩
    have hcard_le : (Aind S').card ≤ (Aind X).card + ((Aind S').filter (fun L => p ∈ L)).card :=
      (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
    have hcard_real : ((Aind S').card : ℝ) ≤
        ((Aind X).card : ℝ) + (((Aind S').filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast hcard_le
    have hvalidX : valid X := by
      simp only [valid] at hS'valid ⊢
      nlinarith
    have hXC : X ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXsub, hvalidX⟩
    have hle : S'.card ≤ X.card := hS'min X hXC
    omega

end Desk2MinDegreeCore

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro S A τ hτ hA
  exact Desk2MinDegreeCore.core S A τ hτ hA
