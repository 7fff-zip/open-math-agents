import Mathlib

/-!
# Record values of (digit sum of F(n)) - n (OEIS A278834)

Source: https://oeis.org/A278834
Credit: @jarrettbranch

A278834 lists the record values of `A004090(n) - n`, where `A004090(n)` is the decimal digit sum of
the Fibonacci number `F(n)`. Its terms are `0, 2, 6, 8, 15, 30, 32, 40, 44, 46, 51, 57, 92`
(attained at `n = 2619` for the last one), and the comments: *Conjectured to be finite and
complete. Indeed it appears that 0.9*n < A004090(n) < n for all sufficiently large n.*

Conventions:
* `v n = (digit sum of F(n)) - n`, computed in `ℤ`.
* Given the known terms, "finite and complete" amounts to: `v n ≤ 92` for every `n`. `main` states
  this.
-/

namespace OMA.S_oeis_a278834

/-- `A004090(n) - n`. -/
def v (n : ℕ) : ℤ := ((Nat.digits 10 (Nat.fib n)).sum : ℤ) - n

/-- A278834 is finite and complete: `92` is the largest value of `A004090(n) - n`. -/
theorem main : ∀ n : ℕ, v n ≤ 92 := by
  sorry

end OMA.S_oeis_a278834
