import Mathlib

/-!
# Record indices of (digit sum of F(n)) - n (OEIS A278833)

Source: https://oeis.org/A278833
Credit: @jarrettbranch

A278833 lists the indices of records of `A004090(n) - n`, where `A004090(n)` is the decimal digit
sum of the Fibonacci number `F(n)`. Its terms are
`0, 6, 11, 16, 58, 178, 195, 273, 695, 862, 989, 2477, 2619`, and the comments: *Conjectured to be
finite and complete. Indeed it appears that 0.9*n < A004090(n) < n for all sufficiently large n.*

Conventions:
* `v n = (digit sum of F(n)) - n`, computed in `ℤ`; `n` is a record index when `v m < v n` for all
  `m < n` (so `0` is one).
* `main` states that the record indices are exactly the thirteen listed terms.
-/

namespace OMA.S_oeis_a278833

/-- `A004090(n) - n`. -/
def v (n : ℕ) : ℤ := ((Nat.digits 10 (Nat.fib n)).sum : ℤ) - n

/-- A278833 is finite and complete. -/
theorem main : {n : ℕ | ∀ m < n, v m < v n} =
    {0, 6, 11, 16, 58, 178, 195, 273, 695, 862, 989, 2477, 2619} := by
  sorry

end OMA.S_oeis_a278833
