import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R3
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

private lemma prune_aux :
    ∀ k : ℕ, ∀ (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (t m : ℕ),
      S.card = k →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      t * S.card + m < A.card →
      ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
        U ⊆ S ∧ L ⊆ A ∧ m < L.card ∧
        (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) ∧
        (∀ p ∈ U, t < (L.filter (fun l => p ∈ l)).card) := by
  intro k
  induction k with
  | zero =>
    intro S A t m hcard hA hlt
    exact ⟨S, A, Finset.Subset.refl _, Finset.Subset.refl _, by omega, hA,
      fun p hp => absurd hp (by rw [Finset.card_eq_zero.mp hcard]; exact Finset.notMem_empty p)⟩
  | succ k ih =>
    intro S A t m hcard hA hlt
    by_cases hall : ∀ p ∈ S, t < (A.filter (fun l => p ∈ l)).card
    · exact ⟨S, A, Finset.Subset.refl _, Finset.Subset.refl _, by omega, hA, hall⟩
    · push Not at hall
      obtain ⟨p, hpS, hple⟩ := hall
      let S' := S.erase p
      let A' := A.filter (fun l => p ∉ l)
      have hScard' : S'.card = k := by
        rw [Finset.card_erase_of_mem hpS, hcard]
        omega
      have hA_split : A.card ≤ (A.filter (fun l => p ∈ l)).card + A'.card := by
        have hsubA : A ⊆ A.filter (fun l => p ∈ l) ∪ A' := fun l hl => by
          by_cases hpl : p ∈ l
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, hpl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hpl⟩)
        exact (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
      have hlt' : t * S'.card + m < A'.card := by
        rw [hScard']
        rw [hcard] at hlt
        nlinarith
      have hA' : ∀ l ∈ A', l ∈ linesWithPointsFor 4 (S' : Set ℝ²) := by
        intro l hl
        obtain ⟨hlA, hpl⟩ := Finset.mem_filter.mp hl
        obtain ⟨⟨a, haS, b, hbS, hab, rfl⟩, hnc⟩ := hA l hlA
        have hap : a ≠ p := fun he => hpl (he ▸ left_mem_affineSpan_pair ℝ a b)
        have hbp : b ≠ p := fun he => hpl (he ▸ right_mem_affineSpan_pair ℝ a b)
        refine ⟨⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hap, haS⟩),
          b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hbp, hbS⟩), hab, rfl⟩, ?_⟩
        have hinter : (line[ℝ, a, b] : Set ℝ²) ∩ (S' : Set ℝ²) = (line[ℝ, a, b] : Set ℝ²) ∩ (S : Set ℝ²) := by
          ext x
          simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.mem_coe, S', Finset.mem_erase]
          exact ⟨fun ⟨hxl, _, hxS⟩ => ⟨hxl, hxS⟩, fun ⟨hxl, hxS⟩ => ⟨hxl, fun hxp => hpl (hxp ▸ hxl), hxS⟩⟩
        rw [hinter]
        exact hnc
      obtain ⟨U, L, hUS', hLA', hmL, hL4, hdeg⟩ := ih S' A' t m hScard' hA' hlt'
      exact ⟨U, L, hUS'.trans (Finset.erase_subset p S), hLA'.trans (Finset.filter_subset _ A),
        hmL, hL4, hdeg⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R3_H2_R1_H2_R3.H1 :=
  fun S A t m hA hlt => prune_aux S.card S A t m rfl hA hlt
