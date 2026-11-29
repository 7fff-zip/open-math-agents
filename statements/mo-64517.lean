import Mathlib

/-!
# Faithful actions of finite groups on topological spaces

Source: https://mathoverflow.net/questions/64517

For a finite group acting faithfully by diffeomorphisms on a manifold, the map from the
isotropy group of a point `x` to germs at `x` of local diffeomorphisms is injective. The
question asks whether the same holds for a finite group acting faithfully by homeomorphisms
on a topological space, that is, whether an element of the isotropy group of `x` that acts as
the identity on a neighbourhood of `x` must be the identity element. This file states that
the answer is no in general.
-/

namespace OMA.S_mo_64517

theorem main : ¬ ∀ (G X : Type) [Group G] [Finite G] [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] [FaithfulSMul G X] (x : X) (g : G),
    g • x = x → (∀ᶠ y in nhds x, g • y = y) → g = 1 := by
  sorry

end OMA.S_mo_64517
