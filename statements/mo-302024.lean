import Mathlib

namespace OMA.S_mo_302024

/-- Squared Frobenius norm `‖M‖_F^2 = ∑_{i, j} M_{ij}^2` of a real `m × n` matrix. -/
def frobSq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2

/-- Exact characterization of the inverse least-squares problem: given matrices `Z ∈ ℝ^{m×n}`
and `Vbar ∈ ℝ^{k×n}`, a full-column-rank matrix `W ∈ ℝ^{m×k}` (meaning `Wᵀ W` is invertible)
has `Vbar` as a minimizer of `V ↦ ‖Z - W V‖_F^2` if and only if `W = U (Uᵀ U)⁻¹` for some
full-column-rank solution `U ∈ ℝ^{m×k}` of the linear system `Uᵀ Z = Vbar`. -/
theorem main : ∀ {m n k : ℕ}
    (Z : Matrix (Fin m) (Fin n) ℝ)
    (Vbar : Matrix (Fin k) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin k) ℝ),
    IsUnit (W.transpose * W) →
    ((∀ V : Matrix (Fin k) (Fin n) ℝ, frobSq (Z - W * Vbar) ≤ frobSq (Z - W * V)) ↔
     ∃ U : Matrix (Fin m) (Fin k) ℝ,
       IsUnit (U.transpose * U) ∧ U.transpose * Z = Vbar ∧ W = U * (U.transpose * U)⁻¹) := by
  sorry

end OMA.S_mo_302024
