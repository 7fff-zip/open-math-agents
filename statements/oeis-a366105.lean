import Mathlib

/-!
# OEIS A366105: number of parts of the n-th partition of n in graded reverse lexicographic order

Source: https://oeis.org/A366105
Credit: Sudharsan Rajendiran

A366105(n) (offset 1) is the number of parts in the `n`-th partition of `n`, when the partitions
of `n` are listed in graded reverse lexicographic order (as in Mathematica, cf. A080577): each
partition is written with its parts in nonincreasing order, and the partitions are listed in
decreasing lexicographic order, starting with `[n]`. The entry states two conjectures:
1. every integer `m > 1` occurs infinitely many times in the sequence;
2. with `f(n)` the greatest (i.e. the first) part of the `n`-th partition of `n`, for every `m`
   there is an index `i` such that `f(i+1), f(i+2), ..., f(i+m)` are consecutive integers.
We state both as a conjunction.

Conventions: `key P` is the list of parts of `P` in nonincreasing order; the `n`-th partition of
`n` is the partition `P` with exactly `n - 1` partitions `Q` of `n` having `key P < key Q`
(lexicographic order on `List ℕ`); since `key` is injective there is exactly one such `P` for
`n ≥ 1` (there are at least `n` partitions of `n`), and `a n`, `f n` are the sums of the number
of parts, respectively the largest part, over this one-element set. In conjecture 2 we read
consecutive integers as increasing ones, `f(i+j) = f(i+1) + (j - 1)` for `1 ≤ j ≤ m` (the data
of `f` increases by 1 along long runs), and `m` ranges over the positive integers.
-/

namespace OMA.S_oeis_a366105

/-- The parts of a partition in nonincreasing order. -/
def key {n : ℕ} (P : Nat.Partition n) : List ℕ := P.parts.sort (· ≥ ·)

open Classical in
/-- The `n`-th partitions of `n` (a one-element set for `n ≥ 1`): the partitions preceded by
exactly `n - 1` partitions in decreasing lexicographic order. -/
noncomputable def nthPart (n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter fun P =>
    (Finset.univ.filter fun Q : Nat.Partition n => key P < key Q).card = n - 1

/-- A366105(n): the number of parts of the `n`-th partition of `n`. -/
noncomputable def a (n : ℕ) : ℕ := ∑ P ∈ nthPart n, P.parts.card

/-- `f(n)`: the greatest part of the `n`-th partition of `n`. -/
noncomputable def f (n : ℕ) : ℕ := ∑ P ∈ nthPart n, P.parts.sup

theorem main :
    (∀ m : ℕ, 1 < m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m}) ∧
      (∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, ∀ j : ℕ, 1 ≤ j → j ≤ m → f (i + j) = f (i + 1) + (j - 1)) := by
  sorry

end OMA.S_oeis_a366105
