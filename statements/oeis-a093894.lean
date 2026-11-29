import Mathlib

/-!
# OEIS A093894: composite numbers all of whose sums of two or more divisors are composite

Source: https://oeis.org/A093894
Credit: Sudharsan Rajendiran

A093894 lists the composite members of A093893, the numbers `n` such that every sum of two or more
(distinct) divisors of `n` is composite. Adam M. Kalman conjectured (Nov 11 2004) that this sequence
is infinite.

Conventions: a sum of two or more divisors is `Sum_{d in s} d` for a subset `s` of `n.divisors`
with at least two elements; such a sum is at least 3, so being composite is the same as not being
prime. A composite number is `1 < n ∧ ¬ n.Prime`.
-/

namespace OMA.S_oeis_a093894

/-- `n` is in A093894: `n` is composite and every sum of at least two distinct divisors of `n`
is not prime. -/
def IsTerm (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ s ∈ n.divisors.powerset, 2 ≤ s.card → ¬ (∑ d ∈ s, d).Prime

theorem main : Set.Infinite {n : ℕ | IsTerm n} := by
  sorry

end OMA.S_oeis_a093894
