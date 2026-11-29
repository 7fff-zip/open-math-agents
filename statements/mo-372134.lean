import Mathlib

/-!
# Frey curve attached to a perfect number: j-invariant and the two rational 2-torsion points
For a natural number `n` let `E_n : y^2 = x (x - σ(n)/2) (x + σ(n)/n)` over `ℚ`, where `σ`
is the sum of divisors. The question states that when `n` is perfect (`σ(n) = 2n`) the
`j`-invariant is `16^2 (n^2+2n+4)^3 / ((2n)^2 (n+2)^2)` and that `(n : 0 : 1)` and
`(-2 : 0 : 1)` are integral points of `E_n`. This file formalizes exactly these two
stated facts (not the open question about further properties for odd perfect numbers).
The curve is the Weierstrass curve with `a₁ = a₃ = a₆ = 0`, `a₂ = b - a`, `a₄ = -a b`
(the expansion of `x (x - a) (x + b)`), the `j`-invariant is `c₄^3 / Δ` (Mathlib's `c₄`
and `Δ`), and the points are shown to satisfy the curve equation.

Source: https://mathoverflow.net/questions/372134

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_372134

/-- The curve `y^2 = x (x - σ(n)/2) (x + σ(n)/n)` over `ℚ`. -/
noncomputable def E (n : ℕ) : WeierstrassCurve ℚ where
  a₁ := 0
  a₂ := (ArithmeticFunction.sigma 1 n : ℚ) / n - (ArithmeticFunction.sigma 1 n : ℚ) / 2
  a₃ := 0
  a₄ := -((ArithmeticFunction.sigma 1 n : ℚ) / 2) * ((ArithmeticFunction.sigma 1 n : ℚ) / n)
  a₆ := 0

theorem main : ∀ n : ℕ, 0 < n → ArithmeticFunction.sigma 1 n = 2 * n →
    (E n).Δ ≠ 0 ∧
    (E n).c₄ ^ 3 / (E n).Δ =
      16 ^ 2 * ((n : ℚ) ^ 2 + 2 * n + 4) ^ 3 / ((2 * n) ^ 2 * (n + 2) ^ 2) ∧
    (E n).toAffine.Equation (n : ℚ) 0 ∧ (E n).toAffine.Equation (-2 : ℚ) 0 := by sorry

end OMA.S_mo_372134
