import Mathlib

/-!
# OEIS A368558: number of fractions i/n in the Cantor set

Source: https://oeis.org/A368558
Credit: Sudharsan Rajendiran

A368558(n) is the number of fractions `i/n` (`0 <= i <= n`) that are in the Cantor set. Charles R
Greathouse IV conjectured (Mar 2026) that the set of primes `p` with `a(p) > 2` has relative density
`0` in the primes (this set begins `3, 13, 757, 1093, 3851, 4561, ...`).

Conventions: the Cantor set is Mathlib's `cantorSet` (the ternary middle-thirds Cantor set); offset 1.
Relative density `0` in the primes means that the number of primes `p <= N` with `a(p) > 2`, divided by
the number of primes `p <= N`, tends to `0` as `N -> oo` (ratio taken in `ℝ`).
-/

namespace OMA.S_oeis_a368558

/-- A368558(n): the number of `i` with `0 <= i <= n` such that `i/n` is in the Cantor set. -/
noncomputable def a (n : ℕ) : ℕ := {i : ℕ | i ≤ n ∧ ((i : ℝ) / n) ∈ cantorSet}.ncard

theorem main :
    Filter.Tendsto
      (fun N : ℕ => ({p : ℕ | p ≤ N ∧ p.Prime ∧ 2 < a p}.ncard : ℝ) / (Nat.primeCounting N : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a368558
