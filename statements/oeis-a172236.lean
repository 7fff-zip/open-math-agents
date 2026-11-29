import Mathlib

/-!
# A172236: Array A(n,k) = n*A(n,k-1) + A(n,k-2), starting A(n,0) = 0, A(n,1) = 1.

Source: https://oeis.org/A172236
Credit: @dogaozden

Claim (Jianing Song, Jul 14 2018): All rows have strong divisibility, that is,
gcd(A(n,k_1), A(n,k_2)) = A(n,gcd(k_1,k_2)) holds for all k_1, k_2 >= 0.

Formalization notes:
* `A n k` is the array entry A(n,k), defined by the recurrence in the NAME:
  A(n,0) = 0, A(n,1) = 1, A(n,k) = n*A(n,k-1) + A(n,k-2). The OEIS array has rows n >= 1
  (the data 0, 0, 1, 0, 1, 1, 0, 1, 2, 2, ... is read by upward antidiagonals starting at
  A(1,0)), so the statement quantifies over n >= 1 and all k_1, k_2 >= 0.
* `Nat.gcd` is the gcd on natural numbers, with gcd(0,0) = 0.
-/

namespace OMA.S_oeis_a172236

/-- The array entry `A(n,k)`: `A(n,0) = 0`, `A(n,1) = 1`, `A(n,k+2) = n*A(n,k+1) + A(n,k)`. -/
def A (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | k + 2 => n * A n (k + 1) + A n k

/-- Every row `n >= 1` of the array is a strong divisibility sequence. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k₁ k₂ : ℕ, Nat.gcd (A n k₁) (A n k₂) = A n (Nat.gcd k₁ k₂) := by
  sorry

end OMA.S_oeis_a172236
