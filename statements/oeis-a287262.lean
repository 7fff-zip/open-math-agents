import Mathlib

/-!
# Number of preimages of even numbers under the sum-of-proper-divisors function (A287262 conjecture)

Source: https://oeis.org/A287262
Credit: @max-otc

Conjecture: there is a real k > 0 such that the number of preimages of an even number n under
s(m) = sum of proper divisors of m is O((log n)^k), as n → ∞ through even n.
Conventions: preimages are counted among positive integers m (m ≥ 1) with s m = n; the big-O is
stated as an explicit constant C and threshold N, over even n ≥ N, with real power (log n)^k.
-/

namespace OMA.S_oeis_a287262

/-- Sum of proper divisors of m. -/
def s (m : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors m, d

/-- Number of positive integers m with s m = n. -/
noncomputable def preimageCount (n : ℕ) : ℕ := {m : ℕ | 0 < m ∧ s m = n}.ncard

theorem main : ∃ k : ℝ, 0 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (preimageCount n : ℝ) ≤ C * (Real.log n) ^ k := by
  sorry

end OMA.S_oeis_a287262
