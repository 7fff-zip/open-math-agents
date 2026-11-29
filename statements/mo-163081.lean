import Mathlib

/-!
# Is the derivative of a sub-Gaussian random function sub-Gaussian?

Source: https://mathoverflow.net/questions/163081 (Amirreza Shaban, 11 Apr 2014).
Credit: @yhay81

Let `f(z)` be a random function of a real variable `z`, differentiable in `z`, such that for
each fixed `z` the random variable `f(z)` is sub-Gaussian. Is the derivative `f'(z)` (for each
fixed `z`) also sub-Gaussian? (The motivating example is `f(z) = cos (w z)` with `w` Gaussian.)

Here a real random variable `Y` is sub-Gaussian when its centering `Y - E[Y]` has a sub-Gaussian
moment generating function, `ProbabilityTheory.HasSubgaussianMGF (Y - E[Y]) c μ` for some
`c`. The random function is `f : ℝ → Ω → ℝ`, differentiable in `z` for every outcome `ω`.
-/

namespace OMA.S_mo_163081

open MeasureTheory ProbabilityTheory

/-- If `f(z)` is sub-Gaussian for every `z`, then so is the derivative `f'(z)` for every `z`. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ℝ → Ω → ℝ),
      (∀ ω, Differentiable ℝ (fun z => f z ω)) → (∀ z, Measurable (f z)) →
      (∀ z, ∃ c, HasSubgaussianMGF (fun ω => f z ω - ∫ ω', f z ω' ∂μ) c μ) →
      ∀ z, ∃ c, HasSubgaussianMGF
        (fun ω => deriv (fun z => f z ω) z - ∫ ω', deriv (fun z => f z ω') z ∂μ) c μ := by
  sorry

end OMA.S_mo_163081
