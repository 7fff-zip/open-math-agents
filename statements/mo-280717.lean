import Mathlib

/-! A sufficient nonlinear growth hypothesis is an at-most-quadratic
bound on the vector field. At a finite blow-up endpoint the squared
norm, continuous on the open solution interval, is then nonintegrable. -/
namespace OMA.S_mo_280717
open Filter Set MeasureTheory
open scoped Topology

theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    Continuous f → (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖f y‖ ≤ C * (1 + ‖y‖ ^ 2)) →
    ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (a T : ℝ), a < T →
      (∀ t ∈ Ico a T, HasDerivAt x (f (x t)) t) →
      Tendsto (fun t => ‖x t‖) (𝓝[<] T) atTop →
      ¬ IntegrableOn (fun t => ‖x t‖ ^ 2) (Ioo a T) := by sorry

end OMA.S_mo_280717
