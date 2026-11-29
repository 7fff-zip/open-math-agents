import Mathlib

/-!
# A234521: Sequence of numbers from A234519 such that A234519(n) > A234519(k) for all k < n.

Source: https://oeis.org/A234521
Credit: @luciusacarr

A234519 lists the positive integers n sorted by decreasing values of
k(n) = sigma(n)^(1/n), where sigma(n) = A000203(n) is the sum of divisors of n.
A234521 lists the record terms of A234519: the terms that are larger than every term
before them. The entry (data 2, 4, 6, 8, 10, 12, 14, ...) records the claim:
a(n) is a supersequence of A002093, the highly abundant numbers
(numbers n such that sigma(n) > sigma(m) for all m < n).

Reading of the source:
* `k n = (sigma n : ℝ) ^ (1 / n : ℝ)` for n ≥ 1.
* In A234519 a number m comes before n exactly when k(m) > k(n). (A234519 conjectures that
  all values k(n) are distinct, so this is the whole order. If ties existed, we treat tied
  numbers as not preceding each other.) So n is a term of A234521 when n ≥ 1 and every
  m ≥ 1 with k(m) > k(n) satisfies m < n.
* n ≥ 1 is highly abundant (A002093) when sigma(m) < sigma(n) for every 1 ≤ m < n.
* The claim: every highly abundant number is a term of A234521.
-/

namespace OMA.S_oeis_a234521

/-- `k(n) = sigma(n)^(1/n)`. -/
noncomputable def k (n : ℕ) : ℝ := ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ^ ((1 : ℝ) / n)

/-- `n` is a record term of A234519: every number listed before `n` is smaller than `n`. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → k n < k m → m < n

/-- `n` is highly abundant (A002093). -/
def HighlyAbundant (n : ℕ) : Prop :=
  1 ≤ n ∧ ∀ m : ℕ, 1 ≤ m → m < n → ArithmeticFunction.sigma 1 m < ArithmeticFunction.sigma 1 n

theorem main : ∀ n : ℕ, HighlyAbundant n → IsTerm n := by
  sorry

end OMA.S_oeis_a234521
