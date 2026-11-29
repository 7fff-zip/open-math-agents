import Mathlib

/-!
# OEIS A355072: distinct consecutive sums, products and differences

Source: https://oeis.org/A355072
Credit: Sudharsan Rajendiran

A355072: a(0) = 0, a(1) = 1; for n > 1, a(n) is the smallest positive number whose sum a(n) + a(n-1)
is distinct from all previous sums a(i) + a(i-1), i = 1..n-1, whose product a(n) * a(n-1) is
distinct from all previous products a(i) * a(i-1), i = 1..n-1, and whose difference |a(n) - a(n-1)|
is distinct from all previous differences |a(i) - a(i-1)|, i = 1..n-1. The entry (Scott R. Shannon,
Jun 2022) conjectures that the sequence contains all the positive integers; we state this.

Conventions: the offset is 0 as in OEIS. `IsSeq a` characterizes the sequence (uniquely, by
induction on `n`): `a 0 = 0`, `a 1 = 1`, and for `n ≥ 1` the term `a (n + 1)` is the least positive
`m` such that `m + a n`, `m * a n` and `|m - a n|` differ from all previous `a i + a (i - 1)`,
`a i * a (i - 1)` and `|a i - a (i - 1)|` with `1 ≤ i ≤ n`. Differences are taken in `ℤ`.
-/

namespace OMA.S_oeis_a355072

/-- `m` is an admissible value for `a (n + 1)`, given the terms `a 0, ..., a n`. -/
def Admissible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ n →
    m + a n ≠ a i + a (i - 1) ∧ m * a n ≠ a i * a (i - 1) ∧
      |(m : ℤ) - a n| ≠ |(a i : ℤ) - a (i - 1)|

/-- `a` is A355072. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ n : ℕ, 1 ≤ n → IsLeast {m : ℕ | Admissible a n m} (a (n + 1))

theorem main : ∀ a : ℕ → ℕ, IsSeq a → ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a355072
