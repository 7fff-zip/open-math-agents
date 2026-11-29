import Mathlib

/-!
# OEIS A247822: values p = sigma(sigma(2k-1)) for k in A247821

Source: https://oeis.org/A247822
Credit: @max-otc

Claim: every term of A247822 is a Mersenne prime (a prime of the form 2^m - 1), and the next terms
a(13..17) are 2305843009213693951 (four times) and 618970019642690137449562111.
Conventions: offset 1. A247821(n) is the n-th (1-indexed) k with sigma(sigma(2k-1)) prime,
taken as `Nat.nth P (n-1)`. a(n) = sigma(sigma(2*A247821(n) - 1)).
Not stated here: nothing omitted.
-/

namespace OMA.S_oeis_a247822

/-- k such that sigma(sigma(2k-1)) is prime (A247821). -/
def P (k : ℕ) : Prop :=
  Nat.Prime (ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (2 * k - 1)))

/-- A247821 with offset 1. -/
noncomputable def A247821 (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- A247822 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 (2 * A247821 n - 1))

theorem main :
    (∀ n : ℕ, 1 ≤ n → ∃ m : ℕ, Nat.Prime (2 ^ m - 1) ∧ a n = 2 ^ m - 1) ∧
    a 13 = 2305843009213693951 ∧ a 14 = 2305843009213693951 ∧
    a 15 = 2305843009213693951 ∧ a 16 = 2305843009213693951 ∧
    a 17 = 618970019642690137449562111 := by
  sorry

end OMA.S_oeis_a247822
