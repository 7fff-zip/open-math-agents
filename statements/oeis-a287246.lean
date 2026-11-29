import Mathlib

/-!
# Number of preimages of even numbers under the sum-of-proper-divisors function (A287246)

Source: https://oeis.org/A287246

Credit: @max-otc

Conjecture: there is a positive real k such that the number of m with s(m) = n, where s(m) is the sum of the proper divisors of m, is O((log n)^k) over even n.
Conventions: s m = sum of Nat.properDivisors m. O(.) is stated as: there exist C and N such that for all even n ≥ N, the count is at most C * (log n)^k, using the real power.
-/

namespace OMA.S_oeis_a287246

/-- Sum of proper divisors of m. -/
def s (m : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors m, d

/-- The number of preimages of an even number n under s is O((log n)^k) for some real k > 0. -/
theorem main : ∃ k : ℝ, 0 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, Even n → N ≤ n →
    ((Set.ncard {m : ℕ | s m = n} : ℕ) : ℝ) ≤ C * (Real.log (n : ℝ)) ^ k := by
  sorry

end OMA.S_oeis_a287246
