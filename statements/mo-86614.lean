import Mathlib

namespace OMA.S_mo_86614

/-- Characterization of when a real `m × n` matrix `A` admits a strictly positive vector `x`
such that `A x` is strictly positive (theorem of the alternative): such an `x` exists if and
only if there is no nonzero nonnegative vector `y` with `Aᵀ y ≤ 0`. -/
theorem main : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ),
    (∃ x : Fin n → ℝ, (∀ j, 0 < x j) ∧ (∀ i, 0 < A.mulVec x i)) ↔
    (∀ y : Fin m → ℝ, (∀ i, 0 ≤ y i) → (∀ j, A.transpose.mulVec y j ≤ 0) → y = 0) := by
  sorry

end OMA.S_mo_86614
