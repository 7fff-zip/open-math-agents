import Mathlib

/-!
# OEIS A289194: earliest sequence whose consecutive products have no isolated binary 1

Source: https://oeis.org/A289194
Credit: Sudharsan Rajendiran

A289194 is the lexicographically earliest sequence of distinct positive terms such that the product
of two consecutive terms has no isolated 1 in its base-2 representation:
1, 3, 2, 6, 4, 7, 8, 12, 5, 11, ... The entry conjectures that this sequence is a permutation of the
natural numbers (the positive integers). Since the terms are distinct by construction, we state that
every positive integer occurs.

Conventions: the sequence is indexed from 0 here, `a 0 = A289194(1) = 1`. Greedy construction:
`a (n + 1)` is the least positive `m` different from `a 0, ..., a n` such that `a n * m` has no
isolated 1, i.e. every set bit `i` of `a n * m` has bit `i + 1` or bit `i - 1` (with `0 < i`) set.
Such an `m` always exists, and the characterization `IsSeq` determines `a` uniquely by induction.
-/

namespace OMA.S_oeis_a289194

/-- `x` has no isolated 1 in base 2: every set bit has a set neighbouring bit. -/
def NoIsolatedOne (x : ℕ) : Prop :=
  ∀ i : ℕ, x.testBit i = true → (x.testBit (i + 1) = true ∨ (0 < i ∧ x.testBit (i - 1) = true))

/-- `a` is A289194 indexed from 0: `a 0 = 1` and each next term is the least admissible new
positive integer. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ ∀ n : ℕ,
    IsLeast {m : ℕ | 0 < m ∧ (∀ k ≤ n, a k ≠ m) ∧ NoIsolatedOne (a n * m)} (a (n + 1))

theorem main : ∀ a : ℕ → ℕ, IsSeq a → ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a289194
