import Mathlib

/-!
# A282175: two products of n distinct primes at distance 2^n

Source: https://oeis.org/A282175
Credit: @R-Dson

`a(n)` is the smallest product `M = p1 * p2 * ... * pn` of `n` distinct primes such that
`M + 2 ^ n = q1 * q2 * ... * qn` is again a product of `n` distinct primes; `a(n) = 0` if there
is no such `M`. Conjecture: `a(n) > 0` for all `n`.

Conventions.
- A number is a product of `n` distinct primes when it is squarefree and has exactly `n` prime
  factors.
- `a(n)` is the infimum in `ℕ` of the set of such `M`, so it is `0` exactly when the set is
  empty. The offset of the entry is `1`.
- Example of the entry: `a(3) = 70`, as `70 = 2 * 5 * 7` and `70 + 2 ^ 3 = 78 = 2 * 3 * 13`.
-/

namespace OMA.S_oeis_a282175

/-- `M` is a product of `n` distinct primes, and so is `M + 2 ^ n`. -/
def Good (n M : ℕ) : Prop :=
  Squarefree M ∧ M.primeFactors.card = n ∧ Squarefree (M + 2 ^ n) ∧ (M + 2 ^ n).primeFactors.card = n

/-- Smallest such `M`, or `0`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {M : ℕ | Good n M}

theorem main : ∀ n : ℕ, 0 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a282175
