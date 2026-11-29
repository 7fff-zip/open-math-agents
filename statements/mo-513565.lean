import Mathlib

/-!
# A conjecture on minimal upper bounds in posets with a top element

Source: https://mathoverflow.net/questions/513565
Credit: @jarrettbranch

For a poset `P` and `a, b ∈ P` let `U(a, b)` be the set of minimal upper bounds of `a` and `b`.
*Conjecture 0: given any poset `P` of order `n` with a single top element, there exists `a, b ∈ P`
with `a ≠ b`, an integer `m ≥ ⌊(n-1)/2⌋`, and two `m`-element subsets of distinct elements
`X = {x_1, …, x_m} ⊆ P \ {b}` and `Y = {y_1, …, y_m} ⊆ P \ {a}` such that
`U(a, x_i) ∩ U(b, y_i) ≠ ∅` for each `i`* (`X`, `Y` need not be disjoint). It is verified for
posets of order `≤ 11`.

Conventions:
* `X` and `Y` are given by injective maps `x, y : Fin m → P`, matched by index.
* "A single top element" means a greatest element. For `n = 1` no `a ≠ b` exists, so the conjecture
  is meant for `n ≥ 2`; `main` states it for all finite posets with at least two elements.
-/

namespace OMA.S_mo_513565

/-- The minimal upper bounds of `a` and `b`. -/
def U {P : Type} [PartialOrder P] (a b : P) : Set P :=
  {u | a ≤ u ∧ b ≤ u ∧ ∀ v, a ≤ v → b ≤ v → v ≤ u → v = u}

/-- Conjecture 0 of mo-513565. -/
theorem main : ∀ (P : Type) [PartialOrder P] [Fintype P], 2 ≤ Fintype.card P →
    (∃ t : P, ∀ p, p ≤ t) →
    ∃ a b : P, a ≠ b ∧ ∃ m : ℕ, (Fintype.card P - 1) / 2 ≤ m ∧ ∃ x y : Fin m → P,
      Function.Injective x ∧ Function.Injective y ∧
      ∀ i, x i ≠ b ∧ y i ≠ a ∧ (U a (x i) ∩ U b (y i)).Nonempty := by
  sorry

end OMA.S_mo_513565
