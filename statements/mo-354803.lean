import Mathlib

/-!
# Logarithm of the Fourier transform?

Source: https://mathoverflow.net/questions/354803
Credit: @Aryan-Poonacha

The question quotes the formula
  log F = 1/4 i π (I - (1 + i) F + F^2 - (1 - i) F^3)
for the unitary discrete Fourier transform and asks whether the analogous formula holds for the
infinite dimensional Fourier transform, with as many niceness assumptions as needed for convergence.

Reading taken here: `F` is the unitary Fourier transform on the Hilbert space `L²(ℝ)` of
square-integrable complex functions on the real line, as a bounded operator (Mathlib's
`𝓕` on `Lp ℂ 2`, the extension of `f ↦ ∫ exp(-2πi x ξ) f(x) dx`). The first comment on the source
(Nate Eldredge) names this setting. On `L²(ℝ)` the operator is bounded, so no convergence question
remains: `log F` is the principal logarithm in the continuous functional calculus of the normal
operator `F`, and the exponential of an operator is the norm-convergent exponential series.

The statement is the displayed formula, with the same coefficients, in both senses of
`logarithm`: the principal logarithm of `F` equals the cubic, and the exponential of the cubic is `F`.
The remark on cumulants in the source is motivation and makes no separate claim.
-/

namespace OMA.S_mo_354803

open MeasureTheory

/-- The Hilbert space `L²(ℝ)` of square-integrable complex-valued functions on the real line. -/
abbrev L2 : Type := Lp (α := ℝ) ℂ 2

/-- The unitary Fourier transform as a bounded operator on `L²(ℝ)`. -/
noncomputable def F : L2 →L[ℂ] L2 := FourierTransform.fourierCLM ℂ L2

/-- The cubic in `F` displayed in the question: `1/4 i π (I - (1 + i) F + F^2 - (1 - i) F^3)`. -/
noncomputable def L : L2 →L[ℂ] L2 :=
  ((1 / 4 : ℂ) * Complex.I * Real.pi) • (1 - (1 + Complex.I) • F + F ^ 2 - (1 - Complex.I) • F ^ 3)

theorem main : cfc Complex.log F = L ∧ NormedSpace.exp L = F := by
  sorry

end OMA.S_mo_354803
