import Mathlib

open Filter
open scoped Topology

/-!
# Stagewise convergence on a directed union

Source: https://mathoverflow.net/questions/392206
Credit: @marcusbuffett

The question asks for a framework for nets which eventually lie in one
stage and converge there to a point of that stage. The filter version
defines a convergence space: the point filter converges, refinements
preserve convergence, and the intersection of two filters converging to
the same point still converges. Here intersection is the supremum in
Mathlib's ordering of filters.

The final clause identifies this convergence exactly with eventual
membership and convergence in one stage. Values before eventual
membership are sent to the putative limit when making the lift.
-/

namespace OMA.S_mo_392206

noncomputable def liftToStage {X : Type} {S : Set X} (y : S) (x : X) : S := by
  classical
  exact if hx : x ∈ S then ⟨x, hx⟩ else y

def stageLimit {X I : Type} (S : I → Set X) [∀ i, TopologicalSpace (S i)]
    (f : Filter X) (x : X) : Prop :=
  ∃ (i : I) (y : S i), (y : X) = x ∧ f ≤ Filter.map Subtype.val (𝓝 y)

theorem main : ∀ (X I : Type) [Preorder I] (S : I → Set X) [∀ i, TopologicalSpace (S i)],
    (∀ x : X, ∃ i, x ∈ S i) →
    (∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k) →
    ∀ hS : Monotone S,
    (∀ (i j : I) (hij : i ≤ j), Continuous (Set.inclusion (hS hij))) →
    (∀ x, stageLimit S (pure x) x) ∧
    (∀ (f g : Filter X) (x : X), f ≤ g → stageLimit S g x → stageLimit S f x) ∧
    (∀ (f g : Filter X) (x : X), stageLimit S f x → stageLimit S g x →
      stageLimit S (f ⊔ g) x) ∧
    (∀ (f : Filter X) (x : X), stageLimit S f x ↔
      ∃ (i : I) (y : S i), (y : X) = x ∧
        (∀ᶠ z in f, z ∈ S i) ∧ Filter.Tendsto (liftToStage y) f (𝓝 y)) := by
  sorry

end OMA.S_mo_392206
