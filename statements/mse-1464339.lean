import Mathlib

/-!
# Rassias' conjecture

Source: https://math.stackexchange.com/questions/1464339
Credit: @jarrettbranch

The question asks how far Rassias' conjecture has been verified, in the formulation: *For every
prime p > 2, there is a prime q, such that (p-1)q - 1 is prime.* (The asker checks it for
`2 < p < 10^9`.)

Conventions:
* `main` states the conjecture.
-/

namespace OMA.S_mse_1464339

/-- Rassias' conjecture. -/
theorem main : ∀ p : ℕ, p.Prime → 2 < p → ∃ q : ℕ, q.Prime ∧ ((p - 1) * q - 1).Prime := by
  sorry

end OMA.S_mse_1464339
