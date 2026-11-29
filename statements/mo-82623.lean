import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Defs.Basic

/-!
# Gluing continuous functions along a chain of dense subsets

Source: https://mathoverflow.net/questions/82623 (Salvo Tringali, 4 December 2011).
Credit: @yhay81

Let `X` and `Y` be topological spaces, `I` a nonempty index set and `(X_i)_{i ∈ I}` a chain of
subsets of `X` (any two are comparable under inclusion) whose union is `X`, each `X_i` dense in
`X`. Let `f_i : X_i → Y` be continuous (for the subspace topology on `X_i`), with `f_j` extending
`f_i` whenever `X_i ⊆ X_j`, and let `f` be the union of the `f_i`. Question 1 asks whether `f` is
then continuous on `X`.

Since the `f_i` are compatible and the `X_i` cover `X`, such a family is the same thing as a single
function `f : X → Y` whose restriction to every `X_i` is continuous; this is how it is stated
here, with `ContinuousOn f (X_i)` (continuity of the restriction for the subspace topology). Only
Question 1 of the post is formalized.
-/

namespace OMA.S_mo_82623

/-- A function whose restriction to each member of a covering chain of dense subsets is
continuous is continuous. -/
theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (I : Type) [Nonempty I]
      (A : I → Set X) (f : X → Y),
      (∀ i j, A i ⊆ A j ∨ A j ⊆ A i) → (⋃ i, A i) = Set.univ → (∀ i, Dense (A i)) →
      (∀ i, ContinuousOn f (A i)) → Continuous f := by
  sorry

end OMA.S_mo_82623
