import Mathlib

/-! The Euclidean operator norm is the variational definition of the
largest singular value. It is the sharp uniform speed constant. The
number of nonzero singular values gives the codimension of the space
of stationary trajectories. -/
namespace OMA.S_mo_154227
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem main : ∀ (n : ℕ) (M : E n →L[ℝ] E n),
    (∀ (x : ℝ → E n) (t : ℝ), HasDerivAt x (M (x t)) t →
      ‖deriv x t‖ ≤ ‖M‖ * ‖x t‖) ∧
    (∀ b : ℝ, 0 ≤ b → (∀ v, ‖M v‖ ≤ b * ‖v‖) → ‖M‖ ≤ b) ∧
    (∀ v : E n, (∀ t : ℝ, HasDerivAt (fun _ : ℝ => v) (M v) t) ↔
      v ∈ LinearMap.ker M.toLinearMap) ∧
    M.toLinearMap.singularValues.support.card = Module.finrank ℝ M.toLinearMap.range ∧
    M.toLinearMap.singularValues.support.card + Module.finrank ℝ M.toLinearMap.ker = n := by sorry

end OMA.S_mo_154227
