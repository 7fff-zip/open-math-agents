import OMAStatements.S_wpc_smale_6_central_configurations

/-!
# Smale's 6th problem: split off at most two bodies

H1 is the case `n ≤ 2`. A collision-free configuration of at most two points is an affine
image `q i = a · i + b` (with `a = q 1 - q 0 ≠ 0` for two bodies) of the single configuration
`i ↦ i`, so one representative suffices. H2 is the remaining case `n ≥ 3`.
-/

-- Credit: @dogaozden

namespace OMA.R_wpc_smale_6_central_configurations_R1

open OMA.S_wpc_smale_6_central_configurations

/-- At most two bodies. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → n ≤ 2 →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

/-- The remaining case: at least three bodies. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 3 ≤ n →
    ∃ T : Finset (Fin n → ℂ), ∀ q, IsCentralConfiguration m q →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

theorem main : H1 → H2 → type_of% @OMA.S_wpc_smale_6_central_configurations.main := by
  intro h1 h2 n m hm
  by_cases h : n ≤ 2
  · exact h1 n m hm h
  · exact h2 n m hm (by omega)

end OMA.R_wpc_smale_6_central_configurations_R1
