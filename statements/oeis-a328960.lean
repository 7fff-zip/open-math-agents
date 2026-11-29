import Mathlib

/-!
# OEIS A328960: partitions with many nontrivial submultisets

Source: https://oeis.org/A328960
Credit: Sudharsan Rajendiran

A328960(n) is the number of integer partitions of `n` whose number of nontrivial submultisets is
greater than their number of distinct parts times their number of parts minus 1. Gus Wiseman
conjectures that these partitions are precisely those that have a pair of multiset partitions such
that no part of one is a submultiset of any part of the other (see A320632); e.g. for `{1,1,2,2}`
the pair `({{1,1},{2,2}}, {{1,2},{1,2}})`. We state this characterization for every partition of
every `n ≥ 1`.

Conventions:
* A partition is a nonempty multiset `m` of positive integers. Its submultisets are the distinct
  `s ≤ m` (`m.powerset.toFinset`); the nontrivial ones exclude `0` and `m`, so their number is
  `#m.powerset.toFinset - 2`. The condition is `#m.powerset.toFinset - 2 > (#m - 1) * #m.toFinset`
  (over `ℤ`), as in the Mathematica program.
* A multiset partition of `m` is a multiset `P` of nonempty multisets with `P.sum = m`. In a pair
  `(P, Q)`, no part of one is a submultiset of a part of the other: `¬ x ≤ y` and `¬ y ≤ x` for all
  `x ∈ P`, `y ∈ Q` (both directions, as in the example; one direction alone always holds for
  `P = {m}` and `Q` the singletons).
-/

namespace OMA.S_oeis_a328960

/-- The counting condition of A328960. -/
def ManySub (m : Multiset ℕ) : Prop :=
  (m.powerset.toFinset.card : ℤ) - 2 > ((m.card : ℤ) - 1) * m.toFinset.card

/-- `P` is a multiset partition of `m`. -/
def IsMultisetPartition (m : Multiset ℕ) (P : Multiset (Multiset ℕ)) : Prop :=
  (∀ x ∈ P, x ≠ 0) ∧ P.sum = m

/-- `m` has a pair of multiset partitions such that no part of one is a submultiset of any part of
the other. -/
def HasIncomparablePair (m : Multiset ℕ) : Prop :=
  ∃ P Q : Multiset (Multiset ℕ), IsMultisetPartition m P ∧ IsMultisetPartition m Q ∧
    ∀ x ∈ P, ∀ y ∈ Q, ¬ x ≤ y ∧ ¬ y ≤ x

/-- Conjecture: a partition satisfies the A328960 condition if and only if it has such a pair of
multiset partitions. -/
theorem main : ∀ m : Multiset ℕ, m ≠ 0 → (∀ x ∈ m, 0 < x) → (ManySub m ↔ HasIncomparablePair m) := by
  sorry

end OMA.S_oeis_a328960
