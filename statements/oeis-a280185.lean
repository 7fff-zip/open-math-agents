import Mathlib

/-!
# OEIS A280185: n minus the digit sum of the n-th Fibonacci number

Source: https://oeis.org/A280185
Credit: Sudharsan Rajendiran

A280185(n) = n - A004090(n) (offset 0), where A004090(n) is the sum of the decimal digits of the
Fibonacci number F(n) = A000045(n). The entry records two conjectures: the sequence is conjectured
to increase to infinity, and M. F. Hasler conjectured (Dec 30 2016) that the sequence takes its
minimum at a(2619) = -92. We state the conjunction: `a(n) → ∞`, `a(2619) = -92`, and
`a(2619) ≤ a(n)` for every `n`.

Conventions: values are in `ℤ`; the digit sum is `(Nat.digits 10 (Nat.fib n)).sum`, and
increase to infinity is `Filter.Tendsto a Filter.atTop Filter.atTop`.
-/

namespace OMA.S_oeis_a280185

/-- A280185(n) = n - (sum of the decimal digits of F(n)). -/
def a (n : ℕ) : ℤ := (n : ℤ) - ((Nat.digits 10 (Nat.fib n)).sum : ℤ)

/-- The sequence tends to infinity, and its minimum is `a(2619) = -92`. -/
theorem main :
    Filter.Tendsto a Filter.atTop Filter.atTop ∧ a 2619 = -92 ∧ ∀ n : ℕ, a 2619 ≤ a n := by
  sorry

end OMA.S_oeis_a280185
