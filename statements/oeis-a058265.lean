import Mathlib

/-!
# OEIS A058265: the tribonacci constant

Source: https://oeis.org/A058265
Credit: Sudharsan Rajendiran

A058265 is the decimal expansion of the tribonacci constant `t`, the real root of
`x^3 - x^2 - x - 1`. Peter Bala conjectured (May 30 2026) that `t` equals
`A(exp(Pi*sqrt(11))) * A(exp(Pi/sqrt(11))) / sqrt(2)`, where
`A(x) = Product_{n >= 0} (1 + x^(2n+1))/(1 - x^(2n+1))` is the g.f. of A080054.

Reading chosen: the product `A(x)` converges only for `|x| < 1`, so the arguments are read as
`exp(-Pi*sqrt(11))` and `exp(-Pi/sqrt(11))` (the nome convention; with these the identity agrees
with `t` to 40 digits numerically, while the literal positive exponents give a divergent product).
`A` is the infinite product `∏'` over `n : ℕ`, which converges at these arguments. We state:
every real root `t` of `x^3 - x^2 - x - 1` equals `A(q₁) * A(q₂) / sqrt 2`.
-/

namespace OMA.S_oeis_a058265

/-- `A(x) = Product_{n >= 0} (1 + x^(2n+1))/(1 - x^(2n+1))`, the g.f. of A080054. -/
noncomputable def A (x : ℝ) : ℝ := ∏' n : ℕ, (1 + x ^ (2 * n + 1)) / (1 - x ^ (2 * n + 1))

theorem main :
    ∀ t : ℝ, t ^ 3 - t ^ 2 - t - 1 = 0 →
      t = A (Real.exp (-(Real.pi * Real.sqrt 11))) * A (Real.exp (-(Real.pi / Real.sqrt 11))) /
        Real.sqrt 2 := by
  sorry

end OMA.S_oeis_a058265
