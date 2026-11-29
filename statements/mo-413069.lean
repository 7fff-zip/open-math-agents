import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A decreasing solution of a Gaussian integro-differential equation

GJC20 asks whether the displayed equation admits a strictly decreasing solution
with initial value 2. We use the classical initial-value interpretation. The
solution is continuous from the right at zero and differentiable at positive
times. Derivative continuity and differentiability at zero are not required.

All integrals are finite Lebesgue integrals. Open integration intervals omit
the diagonal singularity and the value of the derivative at zero. Positivity
of the accumulated inverse square makes its fractional power well-defined.
Values of the function on negative arguments have no effect.

Source: https://mathoverflow.net/questions/413069
Credit: @manolosake
-/

open MeasureTheory Set

namespace OMA.S_mo_413069

/-- Accumulated inverse square of the candidate solution. -/
noncomputable def clock (β : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∫ u in Ioo s t, 1 / β u ^ 2

/-- The density of the standard normal distribution. -/
noncomputable def gaussian (x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- Integrand in the equation at time `t`. For positive clock values,
the product `a * sqrt a` is the three-halves power of `a`. -/
noncomputable def history (β : ℝ → ℝ) (t s : ℝ) : ℝ :=
  let a := clock β s t
  deriv β s * (t - s) / (a * Real.sqrt a) * gaussian ((t - s) / Real.sqrt a)

/-- Does a strictly decreasing solution exist on the nonnegative half-line? -/
theorem main :
    ∃ β : ℝ → ℝ, β 0 = 2 ∧ ContinuousWithinAt β (Ici 0) 0 ∧
      DifferentiableOn ℝ β (Ioi 0) ∧ StrictAntiOn β (Ici 0) ∧
      (∀ s t : ℝ, 0 ≤ s → s < t →
        IntegrableOn (fun u => 1 / β u ^ 2) (Ioo s t) ∧ 0 < clock β s t) ∧
      ∀ t : ℝ, 0 < t →
        IntegrableOn (history β t) (Ioo 0 t) ∧
        deriv β t * β t ^ 2 = (1 / 2 : ℝ) * ∫ s in Ioo 0 t, history β t s := by
  sorry

end OMA.S_mo_413069
