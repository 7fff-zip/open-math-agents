import Mathlib

/-!
# OEIS A092356: UO-sigma multiperfect numbers

Source: https://oeis.org/A092356
Credit: Sudharsan Rajendiran

UO-sigma(n) = A069184(n) is the sum of the divisors d of n such that d or n/d is odd. A092356
lists the n with UO-sigma(n)/n an integer k. The entry conjectures that every positive integer
k ≥ 2 appears as such a ratio: for every k ≥ 2 there is n ≥ 1 with UO-sigma(n) = k n.
-/

namespace OMA.S_oeis_a092356

/-- A069184(n): the sum of the divisors d of n such that d or n/d is odd. -/
def uoSigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => d % 2 = 1 ∨ (n / d) % 2 = 1), d

theorem main : ∀ k : ℕ, 2 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ uoSigma n = k * n := by
  sorry

end OMA.S_oeis_a092356
