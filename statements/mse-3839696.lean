import Mathlib

/-!
# Positivity of the van der Pol quartic at odd arguments

Source: https://math.stackexchange.com/questions/3839696
Credit: @dogaozden

Claim from the question. For odd `n > 1` put
`a_i = ∑_{k=1}^{(n-1)/2} k^i σ(k) σ(n-k)` (`i = 0, 1, 2`) and
`f(x) = x^4 - x^3 + 12 a_0 x^2 - 60 a_1 x + 60 a_2`.
Touchard's recurrence makes every odd perfect number `n` a root of its own `f`.
The asker reports that Sage computations "seem to suggest, that for an odd number `m`,
we have `f(m) > 0` for `m > 1` odd", which would rule out odd perfect numbers.

Formalization notes.
* `σ` is `ArithmeticFunction.sigma 1`, the sum of the positive divisors.
* `a i n` is the asker's `a_i` for the argument `n`, and `f n x` is the quartic built
  from those coefficients; the claim is evaluated at `x = n` itself, as in the asker's
  table (`f(n,n) > 0 ?`).
* Values are taken in `ℤ`, since `f` has negative coefficients.
-/

namespace OMA.S_mse_3839696

open ArithmeticFunction

/-- `a_i(n) = ∑_{k=1}^{(n-1)/2} k^i σ(k) σ(n-k)`. -/
def a (i n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (k : ℤ) ^ i * (sigma 1 k : ℤ) * (sigma 1 (n - k) : ℤ)

/-- The quartic `f(x) = x^4 - x^3 + 12 a_0 x^2 - 60 a_1 x + 60 a_2` attached to `n`. -/
def f (n : ℕ) (x : ℤ) : ℤ :=
  x ^ 4 - x ^ 3 + 12 * a 0 n * x ^ 2 - 60 * a 1 n * x + 60 * a 2 n

/-- The observation in the question: `f(m) > 0` for every odd `m > 1`. -/
theorem main : ∀ m : ℕ, Odd m → 1 < m → 0 < f m (m : ℤ) := by
  sorry

end OMA.S_mse_3839696
