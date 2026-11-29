import OMAReductions.R_mo_514705_R1_H2_R1

/-!
Split the positive-degree residual case by the codimension relative to the
greatest member. The exact-four case admits arbitrary nonnegative weights,
with no additional missing-set or minimum-member-size assumptions. The higher
codimensions retain all original structural hypotheses.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, U.card = m + 4 ∧ (∀ A ∈ F, A ⊆ U)) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, m + 5 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1.H2 := by
  intro h₁ h₂ n m F x hm hU closed hsmall hx
  obtain ⟨U, hUF, hcard, hcover, hhole⟩ := hU
  by_cases h : U.card = m + 4
  · exact h₁ n m F x hm ⟨U,hUF,h,hcover⟩ closed hx
  · exact h₂ n m F x hm ⟨U,hUF,by omega,hcover,hhole⟩ closed hsmall hx

end OMA.R_mo_514705_R1_H2_R1_H2_R1
