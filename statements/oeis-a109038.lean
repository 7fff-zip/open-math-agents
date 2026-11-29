import Mathlib

/-!
# OEIS A109038: irreducible partitions into smaller triangular numbers

Source: https://oeis.org/A109038
Credit: Sudharsan Rajendiran

A109038(n) (offset 0) is the number of partitions of `n` into triangular numbers smaller than `n`
that are irreducible: no subpartition with 2 or more parts sums to a triangular number smaller than
`n`. The entry conjectures that `lim_{n->oo} a(n) = oo`.

Conventions: triangular numbers are the positive numbers `k(k+1)/2` (parts are positive, so `0` never
occurs as a part); a partition is a `Nat.Partition n`; a subpartition is a sub-multiset `t` of its parts
(`t ∈ p.parts.powerset`) with at least 2 elements. The conjecture is `Tendsto a atTop atTop`.
-/

namespace OMA.S_oeis_a109038

/-- `m` is a triangular number `k(k+1)/2`. -/
def IsTri (m : ℕ) : Prop :=
  ∃ k : ℕ, k * (k + 1) / 2 = m

/-- A109038(n): the number of irreducible partitions of `n` into triangular numbers smaller than `n`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Nat.Partition n)).filter (fun p =>
    (∀ x ∈ p.parts, IsTri x ∧ x < n) ∧
      ∀ t ∈ p.parts.powerset, 2 ≤ Multiset.card t → ¬ (IsTri t.sum ∧ t.sum < n))).card

theorem main : Filter.Tendsto a Filter.atTop Filter.atTop := by
  sorry

end OMA.S_oeis_a109038
