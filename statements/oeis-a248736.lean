import Mathlib

/-!
# A248736: Array, read by antidiagonals, of the numbers of digits in the decimal expansion of the number of partitions of b^n employing a conjectured formula. See both the Comments and the Mathematica coding.

Source: https://oeis.org/A248736
Credit: @sobrien032

"This array is based upon the conjectured formula by Charles R Greathouse IV in A077644, adapted to other bases."

For each integer base `b ≥ 2` and exponent `n ≥ 0`, the claimed value of the
array at `(b,n)` is the number of decimal digits of `p(b^n)`, where `p(m)`
counts multisets of positive integers with sum `m`. In particular `b^0 = 1`,
`p(1) = 1`, and the decimal digit count is 1 there. The reported finite
checks do not restrict the ranges of the formula.

The formula takes the integer ceiling of the entire quotient, with natural
logarithms and nonnegative real square roots. This follows the entry's first
Mathematica definition and its displayed values. The cross-check compares that
ceiling with the decimal digit count (the floor of one plus the base-10
logarithm of the positive partition count). A077644 gives a bounded-error
asymptotic for base 10. The equality here is the proposed exact extension in
A248736, as identified by the cross-check and the comment on exactness.

The flattened offset is 1, with the first entry at `(2,0)`. Antidiagonals
run in increasing order of `b+n` and, within each antidiagonal, decreasing
order of `b`. The second field of the offset line is 9, the position of the
first displayed term exceeding 1. The statement is indexed by the equivalent
two-dimensional coordinates.
-/

namespace OMA.S_oeis_a248736

/-- The number of unrestricted integer partitions of `m`. -/
noncomputable def partitionCount (m : ℕ) : ℕ := Fintype.card (Nat.Partition m)

/-- The number of digits in the ordinary decimal expansion of the partition count. -/
noncomputable def partitionDigits (b n : ℕ) : ℕ :=
  (Nat.digits 10 (partitionCount (b ^ n))).length

/-- The predicted digit count at base `b` and exponent `n`. -/
noncomputable def predictedDigits (b n : ℕ) : ℤ :=
  ⌈(Real.pi * Real.sqrt (2 / 3) * Real.sqrt (b : ℝ) ^ n
    - Real.log 48 / 2 - (n : ℝ) * Real.log (b : ℝ)) / Real.log 10⌉

/-- The predicted digit count agrees with the actual digit count at every array entry. -/
theorem main : ∀ b n : ℕ, 2 ≤ b → (partitionDigits b n : ℤ) = predictedDigits b n := by
  sorry

end OMA.S_oeis_a248736
