import Mathlib

/-!
# Firoozbakht conjecture (OEIS A144105 comment)

Source: https://oeis.org/A144105

Credit: @max-otc

The claim is that for all n ≥ 1, prime(n+1)^(1/(n+1)) < prime(n)^(1/n), where prime(1) = 2.
It is stated together with the weaker conjecture (log prime(n+1) / log prime(n))^n < e for all n ≥ 1.
Conventions: prime(n) is Nat.nth Nat.Prime (n-1), so n starts at 1, and the powers are real.
-/

namespace OMA.S_oeis_a144105

/-- The n-th prime, indexed from 1: p 1 = 2, p 2 = 3, ... -/
noncomputable def p (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Firoozbakht's conjecture together with the weaker conjecture, for all n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((p (n+1) : ℝ) ^ ((1:ℝ) / ((n:ℝ) + 1)) < (p n : ℝ) ^ ((1:ℝ) / (n:ℝ))) ∧
    (Real.log (p (n+1) : ℝ) / Real.log (p n : ℝ)) ^ n < Real.exp 1 := by
  sorry

end OMA.S_oeis_a144105
