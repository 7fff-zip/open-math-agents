import Mathlib

/-!
# OEIS A394090: least-squares fit of sin((Pi/2)x)^(1/c) to the quarter-circle

Source: https://oeis.org/A394090
Credit: Sudharsan Rajendiran

Let `I(c) = Integral_(x=0..1) (sin((Pi/2) x)^(1/c) - sqrt(2x - x^2))^2 dx` for `c > 0`. A394090 is
the decimal expansion of the unique positive real `c = 2.2775521138...` minimizing `I`. The entry
conjectures that this constant is transcendental.

Conventions: the power `sin((Pi/2) x)^(1/c)` is the real power `Real.rpow` (the base is nonnegative on
`[0, 1]`) and the integral is the interval integral over `[0, 1]`. The conjecture is stated for any
positive minimizer of `I` over the positive reals (the entry asserts there is exactly one):
such a `c` is transcendental over `ℚ`.
-/

namespace OMA.S_oeis_a394090

/-- The squared-distance integral `I(c)`. -/
noncomputable def I (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, (Real.sin (Real.pi / 2 * x) ^ (1 / c) - Real.sqrt (2 * x - x ^ 2)) ^ 2

theorem main :
    ∀ c : ℝ, 0 < c → (∀ d : ℝ, 0 < d → I c ≤ I d) → Transcendental ℚ c := by
  sorry

end OMA.S_oeis_a394090
