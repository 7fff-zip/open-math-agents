import Mathlib

/-!
# Primes concatenating a 1-digit, 2-digit, …, n-digit square (OEIS A215689)

Source: https://oeis.org/A215689
Credit: @jarrettbranch

A215689: *Smallest prime whose decimal expansion consists of the concatenation of a 1-digit square, a 2-digit square, a 3-digit square, ..., and an n-digit square* (or `0` if there is none). The comments: *We can conjecture that a(n) > 0 for all n*, (i.e. such a prime always exists).

Conventions:
* `n ≥ 2` (for `n = 1` there is no such prime, since 1, 4, 9 are not prime). The blocks are `f 1, …, f n`,
  where `f k` is a square with exactly `k` decimal digits (`(Nat.digits 10 (f k)).length = k`, which
  excludes `0`).
* The concatenation is `Σ_{k=1..n} f(k) · 10^{T(n) - T(k)}` with `T(k) = k(k+1)/2`: the blocks after
  block `k` have `T(n) - T(k)` digits in total.
* `main` states that such a prime exists for every `n ≥ 2`.
-/

namespace OMA.S_oeis_a215689

/-- `T(k) = k(k+1)/2`, the number of digits of the first `k` blocks. -/
def T (k : ℕ) : ℕ := k * (k + 1) / 2

/-- The conjecture of A215689: `a(n) > 0`. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ f : ℕ → ℕ, (∀ k ∈ Finset.Icc 1 n, IsSquare (f k) ∧
    (Nat.digits 10 (f k)).length = k) ∧ (∑ k ∈ Finset.Icc 1 n, f k * 10 ^ (T n - T k)).Prime := by
  sorry

end OMA.S_oeis_a215689
