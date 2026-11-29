import Mathlib

/-!
# A239126: Rectangular array showing the starting values M(n, k), k >= 1, for the Collatz operation (ud)^n, n >= 1, ending in an odd number, 

Source: https://oeis.org/A239126
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a239126

/-- Follow n consecutive up-down pairs and require the last value to be odd.
An up step from odd m gives the even value 3m+1, so the next down step is legal. -/
def followsUD : ℕ → ℕ → Prop
  | 0, m => m % 2 = 1
  | n + 1, m => m % 2 = 1 ∧ followsUD n ((3 * m + 1) / 2)

/-- Number of up moves in a trajectory of the indicated number of steps. -/
def ups : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => if m % 2 = 1 then 1 + ups n (3 * m + 1) else ups n (m / 2)

-- A239126 gives M(n,k) = 2^(n+1) k - 1. Its maximality refers to the
-- number of up moves among words of the same length, which is 2n.
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ m : ℕ,
    (followsUD n m ↔ ∃ k : ℕ, 1 ≤ k ∧ m + 1 = 2 ^ (n + 1) * k) ∧
    (followsUD n m → ups (2 * n) m = n ∧ ∀ x : ℕ, ups (2 * n) x ≤ n) := by
  sorry

end OMA.S_oeis_a239126
