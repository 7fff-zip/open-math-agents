import OMAReductions.R_Erdos388_erdos_388_variants_general_R1

/-!
# Erdős 388, general coefficients (variants.general R1.H2): the upper block cannot be longer

Let `L = (m₁+1)⋯(m₁+k₁)` and `U = (m₂+1)⋯(m₂+k₂)` with `m₁ + k₁ ≤ m₂`. If `k₁ < k₂`, then the
first `k₁` factors of `U` dominate `L` factor by factor and `U` has the further factor
`m₂ + k₂ > m₂ ≥ a`, so `b · U ≥ U ≥ (m₂ + k₂) · L > a · L`. Hence `a · L = b · U` forces
`k₂ ≤ k₁` once `a ≤ m₂`.

* `H1` (proved): no solution with `a ≤ m₂` has `k₁ < k₂`.
* `H2` (open): finiteness of the solutions with `k₂ ≤ k₁`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1

open Finset

/-- A longer upper block is impossible once `a ≤ m₂`. -/
def H1 : Prop :=
  ∀ a b m₁ k₁ m₂ k₂ : ℕ, 0 < a → 0 < b → 2 < k₁ → 2 < k₂ → m₁ + k₁ ≤ m₂ → a ≤ m₂ → k₁ < k₂ →
    a * (∏ i ∈ Icc 1 k₁, (m₁ + i)) ≠ b * (∏ j ∈ Icc 1 k₂, (m₂ + j))

/-- The open case: the lower block is at least as long as the upper one. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b →
    {(m₁, k₁, m₂, k₂) : ℕ × ℕ × ℕ × ℕ |
      2 < k₁ ∧ 2 < k₂ ∧ k₂ ≤ k₁ ∧ m₁ + k₁ ≤ m₂ ∧ a ≤ m₂ ∧ k₂ < m₂ ∧
      (∀ p ∈ (∏ j ∈ Icc 1 k₂, (m₂ + j)).primeFactors, p ≤ m₂) ∧
      a * (∏ i ∈ Icc 1 k₁, (m₁ + i)) = b * (∏ j ∈ Icc 1 k₂, (m₂ + j))}.Finite

theorem main : H1 → H2 → OMA.R_Erdos388_erdos_388_variants_general_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos388_erdos_388_variants_general_R1.H2
  intro a b ha hb
  apply (h2 a b ha hb).subset
  rintro ⟨m₁, k₁, m₂, k₂⟩ ⟨hk1, hk2, hm, ham, hkm, hp, he⟩
  refine ⟨hk1, hk2, ?_, hm, ham, hkm, hp, he⟩
  by_contra hlt
  push_neg at hlt
  exact h1 a b m₁ k₁ m₂ k₂ ha hb hk1 hk2 hm ham hlt he

end OMA.R_Erdos388_erdos_388_variants_general_R1_H2_R1
