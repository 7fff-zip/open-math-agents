import Mathlib

/-!
# OEIS A377570: value multiplicities

Source: https://oeis.org/A377570

Credit: @max-otc

Claim: for every positive integer k there is a positive integer m such that exactly k indices n ≥ 1 have a(n) = m, where a(n) = round((H(n) + exp(H(n))*log(H(n)) + sigma(n))/2).
Conventions: offset 1, H(n) is the n-th harmonic number, `round` is Mathlib's rounding on ℝ (ties cannot be an issue here), and the count is the `Set.ncard` of the set of indices.
-/

namespace OMA.S_oeis_a377570

/-- The n-th harmonic number as a real number. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ)

/-- A377570: round((H(n) + exp(H(n)) * log(H(n)) + sigma(n)) / 2), offset 1. -/
noncomputable def a (n : ℕ) : ℤ :=
  round ((H n + Real.exp (H n) * Real.log (H n) + (ArithmeticFunction.sigma 1 n : ℝ)) / 2)

theorem main : ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧
    Set.ncard {n : ℕ | 1 ≤ n ∧ a n = (m : ℤ)} = k := by
  sorry

end OMA.S_oeis_a377570
