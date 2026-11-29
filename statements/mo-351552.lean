import Mathlib

/-!
# Convergence of Newton iteration with a frozen derivative
Source: https://mathoverflow.net/questions/351552

The question asks for a convergence estimate. The hypothesis bounds
the difference between the identity and the derivative preconditioned
by the inverse derivative at the starting point.
-/

open Filter

namespace OMA.S_mo_351552

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main : ∀ (d : ℕ) (F : E d → E d) (root start : E d)
    (A : E d ≃L[ℝ] E d) (r q : ℝ),
    0 ≤ r → 0 ≤ q → q < 1 → F root = 0 → start ∈ Metric.closedBall root r →
    HasFDerivAt F A.toContinuousLinearMap start →
    (∀ x ∈ Metric.closedBall root r, DifferentiableAt ℝ F x ∧
      ‖ContinuousLinearMap.id ℝ (E d) - A.symm.toContinuousLinearMap.comp (fderiv ℝ F x)‖ ≤ q) →
    let step := fun x : E d ↦ x - A.symm (F x)
    (∀ n : ℕ, dist (step^[n] start) root ≤ q ^ n * dist start root) ∧
      Tendsto (fun n : ℕ ↦ step^[n] start) atTop (nhds root) := by sorry

end OMA.S_mo_351552
