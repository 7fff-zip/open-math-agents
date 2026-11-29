import Mathlib

/-!
# Firoozbakht conjecture and its weaker log-ratio form (OEIS A144104 comments)

Source: https://oeis.org/A144104

Credit: @max-otc

Claim: for all n ≥ 1, prime(n+1)^(1/(n+1)) < prime(n)^(1/n), and also (log prime(n+1) / log prime(n))^n < e.
Convention: prime(n) is the n-th prime with prime(1) = 2, defined as Nat.nth Nat.Prime (n-1); n ranges over n ≥ 1.
The statement is the conjunction of the Firoozbakht conjecture and the weaker conjecture suggested in the comments.
Not stated here: the rewrite log(prime(k+1))/log(prime(k)) < 1 + 1/k, which is equivalent to the first conjunct.
-/

namespace OMA.S_oeis_a144104

/-- The n-th prime, with prime 1 = 2. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Firoozbakht conjecture together with the weaker conjecture `(log p_{n+1} / log p_n)^n < e`. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    ((prime (n + 1) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) < (prime n : ℝ) ^ ((1 : ℝ) / (n : ℝ))) ∧
    ((Real.log (prime (n + 1) : ℝ) / Real.log (prime n : ℝ)) ^ n < Real.exp 1) := by
  sorry

end OMA.S_oeis_a144104
