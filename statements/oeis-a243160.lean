import Mathlib

/-!
# OEIS A243160: least k with k^n - k^(n-1) + ... + (-1)^n prime

Source: https://oeis.org/A243160
Credit: Sudharsan Rajendiran

A243160(n) is the least number `k` such that `k^n - k^(n-1) + k^(n-2) - ... + (-1)^n` is prime,
or `0` if no such `k` exists. The entry states that if `n` is in A006093 (primes minus 1), then
`a(n)` is not `0`; Robert Israel noted (Apr 2026) that this is only a conjecture.
We state the conjecture: for every `n ≥ 1` with `n + 1` prime there is a natural number `k`
for which the alternating sum is prime.

Conventions: `k` ranges over natural numbers (as in the data, e.g. `a(1) = 3`); the alternating
sum is `Sum_{i=0..n} (-1)^i k^(n-i)` computed in `ℤ`, and primality is `Prime` in `ℤ`.
-/

namespace OMA.S_oeis_a243160

/-- `k^n - k^(n-1) + k^(n-2) - ... + (-1)^n`. -/
def altSum (k n : ℕ) : ℤ := ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (k : ℤ) ^ (n - i)

theorem main : ∀ n : ℕ, 1 ≤ n → (n + 1).Prime → ∃ k : ℕ, Prime (altSum k n) := by
  sorry

end OMA.S_oeis_a243160
