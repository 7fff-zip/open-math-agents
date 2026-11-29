import Mathlib

/-!
# MathOverflow 306499: the exponential version of the Catalan-Dickson conjecture

Source: https://mathoverflow.net/questions/306499/is-the-exponential-version-of-catalan-dickson-conjecture-true
Credit: Sudharsan Rajendiran

For natural numbers `n, c, d`, the numbers `c` and `d` are exp-divisors of `n` if `c ^ d = n`;
an exp-divisor is proper if it is not equal to `n`. The aliquot product `t(n)` of `n > 1` is the
product of the (distinct) proper exp-divisors of `n`; e.g. `t(9) = 1 * 2 * 3 = 6` and
`t(256) = 1 * 2 * 4 * 8 * 16 = 1024`. Question 3 asks whether for every `n > 1` the sequence
`t^(k)(n)` ends up constant on `1` or on an exp-perfect number (a fixed point of `t`), or falls into
a loop of exp-sociable numbers (a cycle of `t`). We state that this is true.

Conventions: for `n ≥ 2` every solution of `c ^ d = n` has `2 ≤ c ≤ n` and `1 ≤ d ≤ n`, so the
proper exp-divisors are collected from pairs in `range (n + 1)`; they form a finite set, so each
value is counted once (as in the examples of the question). Since `t` is only defined for `n > 1`,
we set `t n = 1` for `n ≤ 1`; thus reaching `1` makes the sequence constant on `1`. Ending up
constant or in a loop is exactly eventual periodicity of the orbit:
`∃ k p, 0 < p ∧ t^[k + p] n = t^[k] n`.
-/

namespace OMA.S_mo_306499

/-- The proper exp-divisors of `n`: all `c` and `d` with `c ^ d = n`, except `n` itself. -/
def expDivisors (n : ℕ) : Finset ℕ :=
  (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p => p.1 ^ p.2 = n)).biUnion
    (fun p => {p.1, p.2})).erase n

/-- The aliquot product `t(n)`: the product of the proper exp-divisors of `n` (for `n > 1`),
and `1` by convention for `n ≤ 1`. -/
def t (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else ∏ x ∈ expDivisors n, x

theorem main : ∀ n : ℕ, 1 < n → ∃ k p : ℕ, 0 < p ∧ t^[k + p] n = t^[k] n := by
  sorry

end OMA.S_mo_306499
