import Mathlib

/-!
# A join-preservation property of continuous maps versus properness

Source: https://mathoverflow.net/questions/412840

Question (MathOverflow 412840). For a continuous map `f : X → Y` and an open set `V ⊆ X` write
`f^*(V)` for the union of all open `U ⊆ Y` with `f⁻¹(U) ⊆ V`. Say that `f` has property (1)
when `f^*` preserves unions: for every family of open sets `V_i ⊆ X`,
`f^*(⋃ V_i) = ⋃ f^*(V_i)`. Is property (1) equivalent to `f` being proper, for maps between
locally compact Hausdorff spaces?

A comment on the thread shows that it is not: the map from the two-point discrete space to a
point is proper, but for `V_0 = {0}` and `V_1 = {1}` the left side of (1) is the whole point
while the right side is empty.

`main` states the negative answer with Mathlib's `IsProperMap`.
-/

namespace OMA.S_mo_412840

/-- Property (1) of the question: `f^*` preserves unions of open sets. -/
def JoinPreserving {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) : Prop :=
  ∀ (ι : Type) (V : ι → Set X), (∀ i, IsOpen (V i)) →
    ⋃₀ {U : Set Y | IsOpen U ∧ f ⁻¹' U ⊆ ⋃ i, V i} =
      ⋃ i, ⋃₀ {U : Set Y | IsOpen U ∧ f ⁻¹' U ⊆ V i}

/-- It is not true that, for continuous maps between locally compact Hausdorff spaces, being
proper is equivalent to property (1). -/
theorem main :
    ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]
      [T2Space X] [LocallyCompactSpace Y] [T2Space Y] (f : X → Y), Continuous f →
        (IsProperMap f ↔ JoinPreserving f) := by
  sorry

end OMA.S_mo_412840
