import Mathlib

/-!
# MathOverflow 370047: odd solutions of σ(σ(x²)) = 2xσ(x)

Source: https://mathoverflow.net/questions/370047
Credit: Sudharsan Rajendiran

Let `σ` be the sum-of-divisors function. The question asks whether `σ(σ(x^2)) = 2xσ(x)` has any odd
solutions (the solutions up to `10^6` are `9516` and `380640`, both even), and conjectures that it
has none. We state the conjecture.

Conventions: `σ` is `ArithmeticFunction.sigma 1`; odd numbers are automatically positive.
-/

namespace OMA.S_mo_370047

open ArithmeticFunction

theorem main : ∀ x : ℕ, Odd x → sigma 1 (sigma 1 (x ^ 2)) ≠ 2 * x * sigma 1 x := by
  sorry

end OMA.S_mo_370047
