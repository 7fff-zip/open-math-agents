import Mathlib

/-!
# Estimate for Levy metric

Source: https://mathoverflow.net/questions/185800/estimate-for-levy-metric
Credit: @xor2k

The question (MathOverflow 185800) reads:
  In the Encyclopedia of Mathematics there is an inequality for Levy metric ($d_L$):
  $$d_L(E,F) \leq \{\beta_r(F)\}^{r/(r+1)},$$
  where $E$ is a a distribution that is degenerate at zero, $\beta_r(F)$, $r>0$ is an absolute
  moment of the distribution $F$ [...].
  I cannot prove this inequality. I can get only
  $$d_L(E,F) \leq \{\beta_r(F)\}^{1/(r+1)}.$$
  Do you have any ideas how to get $r/(r+1)$?

What is stated: the inequality the asker is trying to prove, for every `r > 0` and every
probability distribution `F` on the real line with finite absolute moment of order `r`.

Conventions:
* A distribution on the real line is a probability measure `μ` on `ℝ`; its distribution function
  is Mathlib's `ProbabilityTheory.cdf μ`, `x ↦ μ (-∞, x]` (right-continuous).
* The Levy metric is the usual one (as in the Encyclopedia of Mathematics):
  `d_L(F, G) = inf {h > 0 : F(x - h) - h ≤ G(x) ≤ F(x + h) + h for all real x}`, written
  `levyDist μ ν` with `F = cdf μ`, `G = cdf ν`.
* `E` is the distribution degenerate at zero, the Dirac measure at `0`.
* The absolute moment of order `r` is `β_r(F) = ∫ |x|^r dF(x)`, written `absMoment r μ`; its
  finiteness is a hypothesis (`Integrable (fun x => |x| ^ r) μ`), otherwise the right side is
  infinite and there is nothing to prove.
* `r` ranges over the positive reals, and the power `^ (r / (r + 1))` is the real power.
-/

namespace OMA.S_mo_185800

open MeasureTheory ProbabilityTheory

/-- The Levy metric between the distributions with distribution functions `cdf μ`, `cdf ν`. -/
noncomputable def levyDist (μ ν : Measure ℝ) : ℝ :=
  sInf {h : ℝ | 0 < h ∧ ∀ x : ℝ, cdf μ (x - h) - h ≤ cdf ν x ∧ cdf ν x ≤ cdf μ (x + h) + h}

/-- The absolute moment of order `r`: `β_r = ∫ |x|^r dμ`. -/
noncomputable def absMoment (r : ℝ) (μ : Measure ℝ) : ℝ := ∫ x, |x| ^ r ∂μ

/-- The inequality `d_L(E, F) ≤ β_r(F)^(r/(r+1))` of the question, `E` degenerate at zero. -/
theorem main : ∀ r : ℝ, 0 < r → ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
    Integrable (fun x => |x| ^ r) μ →
    levyDist (Measure.dirac 0) μ ≤ absMoment r μ ^ (r / (r + 1)) := by
  sorry

end OMA.S_mo_185800
