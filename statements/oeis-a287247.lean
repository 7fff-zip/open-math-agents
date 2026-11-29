import Mathlib

/-!
# A287247 conjecture: preimages of even numbers under the sum-of-proper-divisors function

Source: https://oeis.org/A287247
Credit: @max-otc

Conjecture: there is a positive real k such that the number of m with s(m) = n, where s(m) is the sum of proper divisors of m, is O((log n)^k) over even n.
Conventions: n ranges over even naturals n ≥ 2 (so log n > 0). The bound is uniform, with a constant C, for all such n. Preimages m are counted in ℕ.
-/

namespace OMA.S_oeis_a287247

/-- Sum of proper divisors of m. -/
def s (m : ℕ) : ℕ := ∑ d ∈ Nat.properDivisors m, d

/-- Number of preimages of n under s. -/
noncomputable def preimCount (n : ℕ) : ℕ := {m : ℕ | s m = n}.ncard

theorem main : ∃ k : ℝ, 0 < k ∧ ∃ C : ℝ, ∀ n : ℕ, Even n → 2 ≤ n →
    (preimCount n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ k := by
  sorry

end OMA.S_oeis_a287247
