import Mathlib

/-!
# OEIS A337497: lower bound conjecture

Source: https://oeis.org/A337497

Credit: @max-otc

Claim: for every n > 1, a(n) > log(n)^(sqrt(2) * log(n)), where a(n) is the smallest k with exactly n bases b such that k written in base b contains the digit b-1.
Conventions: bases b range over 2..k+1 (larger bases cannot contain digit b-1). The conjecture is stated as: every k with exactly n such bases satisfies k > log(n)^(sqrt 2 * log n), which is the same as a(n) exceeding the bound whenever a(n) exists. Real.log is the natural log, with a real power (rpow).
Not stated here: the case a(n) = -1 (no such k), which the statement does not constrain.
-/

namespace OMA.S_oeis_a337497

/-- Number of bases b in 2..k+1 such that the base-b digits of k contain b-1. -/
def cnt (k : ℕ) : ℕ :=
  ((Finset.Icc 2 (k + 1)).filter (fun b => (b - 1) ∈ Nat.digits b k)).card

theorem main : ∀ n : ℕ, 1 < n → ∀ k : ℕ, cnt k = n →
    Real.log (n : ℝ) ^ (Real.sqrt 2 * Real.log (n : ℝ)) < (k : ℝ) := by
  sorry

end OMA.S_oeis_a337497
