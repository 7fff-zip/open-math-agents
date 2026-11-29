import Mathlib

/-!
# Fibonacci numbers whose digit product is a perfect power (OEIS A373116)

Source: https://oeis.org/A373116
Credit: @jarrettbranch

A373116 lists the Fibonacci numbers whose product of decimal digits is a positive perfect power
(A001597). The comments: *Since the product of the digits of Fibonacci(k) is required to be
positive, Fibonacci(k) does not have zero as a digit. For this reason this list is probably finite,
since it is conjectured that there are only finitely many* zeroless Fibonacci numbers.

Conventions:
* Perfect powers are `a^b` with `b ≥ 2` (A001597, which includes `1`).
* `main` states that the list is finite.
-/

namespace OMA.S_oeis_a373116

/-- `m` is a perfect power. -/
def IsPerfectPower (m : ℕ) : Prop := ∃ a b : ℕ, 2 ≤ b ∧ m = a ^ b

/-- A373116 is finite. -/
theorem main : {F : ℕ | ∃ k, F = Nat.fib k ∧ 0 < (Nat.digits 10 F).prod ∧
    IsPerfectPower (Nat.digits 10 F).prod}.Finite := by
  sorry

end OMA.S_oeis_a373116
