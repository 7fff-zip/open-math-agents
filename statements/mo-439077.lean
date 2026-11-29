import Mathlib

/-!
# When finite-dimensional restriction detects surjectivity

Source: https://mathoverflow.net/questions/439077
Credit: @marcusbuffett

The question asks what a restriction functor on finite-dimensional complex
representations can detect about surjectivity. When S is finite-dimensional
over ℂ, it suffices that every R-invariant complex subspace of the restricted
left regular S-module is S-invariant. That is the subobject condition applied
to the regular representation. It also follows from fullness and closure of
the essential image under subobjects.

There is no general implication from even an equivalence of these categories.
For K = ℂ(t), the diagonal map K → K × K is not surjective. Both representation
categories contain only zero objects, as expressed by the two subsingleton
clauses. The algebras are free of ranks one and two over the common
commutative algebra K embedded via the diagonal.
-/

namespace OMA.S_mo_439077

noncomputable def diagonal : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ × RatFunc ℂ :=
  (AlgHom.id ℂ (RatFunc ℂ)).prod (AlgHom.id ℂ (RatFunc ℂ))

theorem main : (∀ (R S : Type) [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    [FiniteDimensional ℂ S] (f : R →ₐ[ℂ] S),
    (∀ W : Submodule ℂ S,
      (∀ r w, w ∈ W → f r * w ∈ W) → ∀ s w, w ∈ W → s * w ∈ W) →
    Function.Surjective f) ∧
  (¬ Function.Surjective diagonal) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ) V], Subsingleton V) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Module (RatFunc ℂ × RatFunc ℂ) V] [IsScalarTower ℂ (RatFunc ℂ × RatFunc ℂ) V],
    Subsingleton V) := by
  sorry

end OMA.S_mo_439077
