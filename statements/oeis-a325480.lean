import Mathlib

/-!
# OEIS A325480: largest run of n consecutive integers with at most n prime divisors

Source: https://oeis.org/A325480
Credit: Sudharsan Rajendiran

A325480(n), `n ≥ 3`, is the largest integer `m` such that the product of the `n` consecutive integers
`m, m+1, ..., m+n-1` is divisible by at most `n` primes. The entry states that each term is only
conjectured (verified up to `10^6`). We state the conjecture for the first 37 listed terms
`n = 3, ..., 39`: each listed value is the greatest such `m`.

Conventions: `m` ranges over positive integers (for `m ≤ 0` the product is 0 or has the same prime
divisors as a product of positive integers no larger than `n - 1 + |m|`, which is irrelevant for the
largest `m`); the number of primes dividing a positive integer `x` is `x.primeFactors.card`. The
terms below are A325480(3), ..., A325480(39); we recomputed them with a search up to `2 * 10^5`.
-/

namespace OMA.S_oeis_a325480

/-- The listed terms A325480(3), ..., A325480(39). -/
def terms : List ℕ :=
  [16, 24, 24, 45, 48, 49, 120, 120, 125, 189, 240, 240, 350, 350, 350, 350, 374, 494, 494, 714,
    714, 714, 714, 825, 832, 1078, 1078, 1078, 1078, 1425, 1440, 1440, 1856, 2175, 2175, 2175, 2175]

/-- The set of positive `m` such that `m (m+1) ... (m+n-1)` has at most `n` prime divisors. -/
def S (n : ℕ) : Set ℕ :=
  {m : ℕ | 1 ≤ m ∧ (∏ j ∈ Finset.range n, (m + j)).primeFactors.card ≤ n}

theorem main : ∀ i < terms.length, IsGreatest (S (i + 3)) (terms.getD i 0) := by
  sorry

end OMA.S_oeis_a325480
