import Mathlib

/-!
# Goldbach-related conjecture: A266948(n) > 0 for all n > 1

Source: https://oeis.org/A266951

Credit: @max-otc

The quoted conjecture in the comments of A266951 is that A266948(n) > 0 for all n > 1. In other words, for every n > 1 there is a prime p such that p-2 and 6n-p are also prime.
A266948 has offset 0 and is defined as the least such prime p, or 0 if none exists. This is encoded with sInf, since sInf of the empty set is 0.
Natural subtraction truncates at 0, which is not prime, so truncation never creates spurious witnesses.
Not stated here: the heuristic remark that the record values A266951 and their indices A266950 estimate the growth of an upper bound.
-/

namespace OMA.S_oeis_a266951

/-- A266948: least prime p such that p-2 and 6n-p are also prime, or 0 if no such prime exists. -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ (p - 2).Prime ∧ (6 * n - p).Prime}

theorem main : ∀ n : ℕ, 1 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a266951
