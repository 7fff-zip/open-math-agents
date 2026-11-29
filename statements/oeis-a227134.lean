import Mathlib

/-!
# OEIS A227134: partitions with parts repeated at most twice, repetition only at odd index

Source: https://oeis.org/A227134
Credit: Sudharsan Rajendiran

A227134(n) is the number of partitions of `n` with parts repeated at most twice, where a repetition
is only allowed if the first of the two equal parts has an odd index, the parts being listed in
increasing order with first index 1. A227135(n) is the same count with even index in place of odd index. A182372(n) is the
number of (finite) sets `S` of nonnegative integers with perimeter `n`, where the perimeter is the sum
of the elements of `S` whose predecessor and successor are not both in `S`. Joerg Arndt conjectured
that A227134(n) + A227135(n) = A182372(n) for `n ≥ 0` (verified for `n < 1200` by Patrick Devlin,
Jul 2013). We state this identity.

Conventions: partitions are `Nat.Partition n`. If a part `v` occurs twice, its first occurrence in the
increasing list has index `1 + #{parts < v}` (counted with multiplicity), so odd index means the
number of parts smaller than `v` is even. In a set of perimeter `n` every element is at most `n`
(the maximum is always counted), so the sets are subsets of `{0, ..., n}`; the element `0` always
counts (with value `0`) since it has no predecessor in the nonnegative integers. The definitions
reproduce the listed data of A227134, A227135 and A182372 (checked numerically).
-/

namespace OMA.S_oeis_a227134

/-- The partition condition: parts occur at most twice, and a part `v` occurring twice has a number
of smaller parts (with multiplicity) of parity `r` (`r = 0`: odd index; `r = 1`: even index). -/
abbrev Good (r : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  ∀ v ∈ p.parts, p.parts.count v ≤ 2 ∧
    (p.parts.count v = 2 → (p.parts.filter (· < v)).card % 2 = r)

/-- A227134(n): first index of a repeated part is odd. -/
def A227134 (n : ℕ) : ℕ := (Finset.univ.filter fun p : n.Partition => Good 0 p).card

/-- A227135(n): first index of a repeated part is even. -/
def A227135 (n : ℕ) : ℕ := (Finset.univ.filter fun p : n.Partition => Good 1 p).card

/-- The perimeter of a finite set `S` of nonnegative integers. -/
def perim (S : Finset ℕ) : ℕ :=
  ∑ s ∈ S.filter (fun s => s = 0 ∨ s - 1 ∉ S ∨ s + 1 ∉ S), s

/-- A182372(n): the number of sets of nonnegative integers with perimeter `n`. -/
def A182372 (n : ℕ) : ℕ := ((Finset.range (n + 1)).powerset.filter fun S => perim S = n).card

theorem main : ∀ n : ℕ, A227134 n + A227135 n = A182372 n := by
  sorry

end OMA.S_oeis_a227134
