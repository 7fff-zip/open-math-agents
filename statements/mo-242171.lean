import Mathlib

/-!
# MathOverflow 242171: transformation inverting distances between two sets of diameter 1

Source: https://mathoverflow.net/questions/242171
Credit: Sudharsan Rajendiran

Let `S₁, S₂` be two finite disjoint sets of points in the plane, each of diameter at most `1`.
The question asks whether there always exists a map `f : S₁ ∪ S₂ → ℝ²` such that `f(S₁)` and
`f(S₂)` again have diameter at most `1`, and for all `s₁ ∈ S₁`, `s₂ ∈ S₂` we have
`d(s₁, s₂) ≤ 1` if and only if `d(f s₁, f s₂) > 1`.

The asker poses this as an open yes/no question without a conjectured answer. The only answer
shows that the answer is negative for infinite sets (two opposite sides of a unit square), an
argument that does not apply to the finite sets of the question. We state the question as posed,
in its positive form (such a map always exists for finite sets).

Conventions: the plane is `EuclideanSpace ℝ (Fin 2)`; the sets are `Finset`s; diameter at most `1`
is stated pointwise (`dist x y ≤ 1` for all `x, y` in the set); the map `f` is any function on the
plane, of which only its values on `S₁ ∪ S₂` matter.
-/

namespace OMA.S_mo_242171

/-- The Euclidean plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- A set of points has diameter at most `1`. -/
def DiamLeOne (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1

theorem main :
    ∀ S₁ S₂ : Finset Plane, Disjoint S₁ S₂ → DiamLeOne (S₁ : Set Plane) →
      DiamLeOne (S₂ : Set Plane) →
      ∃ f : Plane → Plane, DiamLeOne (f '' (S₁ : Set Plane)) ∧
        DiamLeOne (f '' (S₂ : Set Plane)) ∧
        ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, (dist s₁ s₂ ≤ 1 ↔ 1 < dist (f s₁) (f s₂)) := by
  sorry

end OMA.S_mo_242171
