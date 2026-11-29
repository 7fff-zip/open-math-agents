import Mathlib

/-!
# OEIS A359868: smallest prime q making A305411(n) + q a square

Source: https://oeis.org/A359868
Credit: Sudharsan Rajendiran

A359868(n) is the smallest prime `q` such that `A305411(n) + q` is a square, where A305411 lists
the primes `p` such that `p + q` is not a square for any prime `q ≤ p`. The entry remarks that
A305411 is conjectured to have only 103 terms. We state that the set of such primes has exactly
103 elements (`Set.ncard` of an infinite set is 0 in Lean, so this also asserts finiteness).
-/

namespace OMA.S_oeis_a359868

/-- `p` is a term of A305411: a prime such that `p + q` is not a square for any prime `q ≤ p`. -/
def IsA305411 (p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ p → ¬ IsSquare (p + q)

theorem main : Set.ncard {p : ℕ | IsA305411 p} = 103 := by
  sorry

end OMA.S_oeis_a359868
