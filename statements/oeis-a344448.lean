import Mathlib

/-!
# OEIS A344448: primes p with p^(2*3^k) + p^(3^k) + 1 prime

Source: https://oeis.org/A344448
Credit: Sudharsan Rajendiran

A344448 is the square array read by antidiagonals upwards with `T(n,k)` (for `k ≥ 0`) the `n`-th
prime `p` such that `p^(2*3^k) + p^(3^k) + 1` is prime. Martin Becker (May 2021) writes that it is
conjectured that all columns are infinite. We state this: for every `k ≥ 0` there are infinitely
many primes `p` with `p^(2*3^k) + p^(3^k) + 1` prime.
-/

namespace OMA.S_oeis_a344448

/-- The set of primes `p` such that `p^(2*3^k) + p^(3^k) + 1` is prime (column `k` of A344448). -/
def column (k : ℕ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ (p ^ (2 * 3 ^ k) + p ^ (3 ^ k) + 1).Prime}

theorem main : ∀ k : ℕ, (column k).Infinite := by
  sorry

end OMA.S_oeis_a344448
