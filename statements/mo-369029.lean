import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Is the maximum of the derivative of a Sobolev function bounded by the norm of the derivative?

Source: https://mathoverflow.net/questions/369029 (qwer1304, 13 August 2020)

Credit: @yhay81

For `f ∈ W^{s,2}(Ω)` with `s > d/2` one has `|f x| ≤ M ‖f‖_{H^s}`. The question asks whether
also `|∇f x| ≤ M' ‖∇f‖_{L²}` for some constant `M'`.

Mathlib has no Sobolev spaces, so this states the special case used in the answer on
MathOverflow: `d = 1`, `s = 1`, `Ω = (-1, 1)` and the point `x = 0`, for smooth functions
`f : ℝ → ℝ` (whose restrictions to `(-1, 1)` lie in `H^1(-1, 1)`). The claim stated is that one
constant `M'` works for all of them, with `‖f'‖_{L²(-1,1)}` written as the square root of
`∫ x in -1..1, (f' x)^2`. The general claim for other `d`, `s`, `Ω` and points is not stated.
-/

namespace OMA.S_mo_369029

theorem main :
    ∃ M' : ℝ, ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      |deriv f 0| ≤ M' * Real.sqrt (∫ x in (-1 : ℝ)..1, (deriv f x) ^ 2) := by
  sorry

end OMA.S_mo_369029
