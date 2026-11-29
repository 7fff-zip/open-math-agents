import Mathlib

/-!
# OEIS A268867: numbers `m² + 1` between consecutive twin `k² + 1` primes

Source: https://oeis.org/A268867
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of integers of the form `m² + 1` between two consecutive pairs of primes of
the same form, i.e. between two consecutive "twin `k² + 1` primes" `(k² + 1, (k + 2)² + 1)`
(offset 1: `0, 7, 7, 27, 67, …`; the pairs occur for `k = 2, 4, 14, 24, 54, …`, e.g. there are
`7` numbers `m² + 1`, namely `50, 65, …, 170`, between the pairs `(4² + 1, 6² + 1)` and
`(14² + 1, 16² + 1)`). The entry states Conjecture 1: the sequence is infinite.

Conventions:
* A twin `k² + 1` prime pair is a `k` such that `k² + 1` and `(k + 2)² + 1` are both prime.
* The sequence has one term for each pair of consecutive such `k`, so it is infinite exactly when
  there are infinitely many such `k`; this is the form stated in `main`.
-/

namespace OMA.S_oeis_a268867

/-- The conjecture stated in the entry: the sequence is infinite, i.e. there are infinitely many
`k` with `k² + 1` and `(k + 2)² + 1` both prime. -/
theorem main : {k : ℕ | (k ^ 2 + 1).Prime ∧ ((k + 2) ^ 2 + 1).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a268867
