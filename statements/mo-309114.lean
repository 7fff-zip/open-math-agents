import Mathlib

/-!
# About product of PSD matrices

Source: https://mathoverflow.net/questions/309114

The first part of the question asks whether, for real symmetric positive semidefinite
matrices `A` and `B` (positive semidefinite meaning `vᵀ M v ≥ 0` for every real vector `v`),
the product `A * B` is positive semidefinite in the same quadratic-form sense if and only if
`A * B` is symmetric. The statement below records that this equivalence does not hold for
all sizes and all such pairs.
-/

namespace OMA.S_mo_309114

open Matrix

theorem main :
    ¬ ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
      Aᵀ = A → (∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (A *ᵥ v)) →
      Bᵀ = B → (∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (B *ᵥ v)) →
        ((∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ ((A * B) *ᵥ v)) ↔ (A * B)ᵀ = A * B) := by
  sorry

end OMA.S_mo_309114
