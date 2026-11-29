import Mathlib

/-!
# Covering the integers by two kinds of three-element sets (IMO Shortlist 2001 problem C4): extensions and generalizations?

Source: https://mathoverflow.net/questions/70501/covering-the-integers-by-two-kinds-of-three-element-sets-imo-shortlist-2001-pro
Credit: @xor2k

The question (MathOverflow 70501) reads:
  Let u and v be two positive integers. A set of three integers {x, y, z} with x < y < z is
  called historic if {z-y, y-x} = {u, v}. Then, the set of all nonnegative integers can be
  written as a union of pairwise disjoint historic sets.
  [...]
  (3) Is there a positive integer n such that the set {0, 1, 2, ..., n} is a union of pairwise
  disjoint historic sets?

What is stated: only question (3), with the answer YES for every pair of positive integers
u, v. Questions (1) and (2) (periodic coverings of all nonnegative integers) and (4) (four-element
sets, which the answer on the page calls open) are not stated.

Conventions:
* `u` and `v` are arbitrary positive integers, as in the first sentence of the post; `u = v` is
  allowed (then {u, v} = {u}).
* A historic set is a `Finset ℕ` of the form {x, y, z} with x < y < z and, as finite sets,
  {z - y, y - x} = {u, v} (the subtractions are of naturals with y < z and x < y, so they are
  exact). Its elements lie in {0, ..., n}, so natural numbers suffice.
* {0, 1, ..., n} is `Finset.range (n + 1)`; it is a union of pairwise disjoint historic sets when
  there is a finite family `P` of historic sets, pairwise disjoint, whose union is that set.
-/

namespace OMA.S_mo_70501

/-- `T` is historic for `u, v`: `T = {x, y, z}` with `x < y < z` and `{z - y, y - x} = {u, v}`. -/
def IsHistoric (u v : ℕ) (T : Finset ℕ) : Prop :=
  ∃ x y z : ℕ, x < y ∧ y < z ∧ T = {x, y, z} ∧ ({z - y, y - x} : Finset ℕ) = {u, v}

/-- Question (3), answered YES for all positive `u, v`: some `{0, ..., n}` with `n` positive is a
union of pairwise disjoint historic sets. -/
theorem main :
    ∀ u v : ℕ, 0 < u → 0 < v → ∃ n : ℕ, 0 < n ∧ ∃ P : Finset (Finset ℕ),
      (∀ T ∈ P, IsHistoric u v T) ∧ (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      P.biUnion id = Finset.range (n + 1) := by
  sorry

end OMA.S_mo_70501
