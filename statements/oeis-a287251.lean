import Mathlib

/-!
# OEIS A287251 site conjecture: preimages of the sum-of-proper-divisors function

Source: https://oeis.org/A287251
Credit: @max-otc

Conjecture: there is a real k > 0 such that the number of preimages of an even number n
under s(m) = sum of proper divisors of m is O((log n)^k), as n → ∞ through even n.
Conventions: preimages are positive integers m with s(m) = n; the count is the ncard of that set.
Big-O is stated explicitly: there exist C and N such that for all even n ≥ N the count is ≤ C (log n)^k.
-/

namespace OMA.S_oeis_a287251

/-- Number of positive integers m whose sum of proper divisors equals n. -/
noncomputable def preimageCount (n : ℕ) : ℕ :=
  {m : ℕ | 0 < m ∧ ∑ d ∈ m.properDivisors, d = n}.ncard

theorem main : ∃ k : ℝ, 0 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (preimageCount n : ℝ) ≤ C * (Real.log n) ^ k := by
  sorry

end OMA.S_oeis_a287251
