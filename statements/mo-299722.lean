import Mathlib

/-!
# A graph without maximal vertex-transitive induced subgraphs

Source: https://mathoverflow.net/questions/299722
Credit: Sudharsan Rajendiran

The question (precise formulation in the post): is there a simple undirected graph `G = (V, E)`
such that for every subset `S ⊆ V` for which the induced graph `(S, E ∩ [S]²)` is
vertex-transitive, there is a set `T ⊆ V` with `S ⊆ T`, `T ≠ S`, such that the induced graph on
`T` is also vertex-transitive? That is, `G` has no maximal vertex-transitive induced subgraph.
We state that such a graph exists.

Conventions: a simple graph is `G : SimpleGraph V` on some type `V` (necessarily infinite for an
example). The induced graph on `S : Set V` is `G.induce S`; it is vertex-transitive iff for all
`u v ∈ S` some graph automorphism of `G.induce S` maps `u` to `v` (the empty graph is
vertex-transitive vacuously). `S ⊂ T` is strict inclusion.
-/

namespace OMA.S_mo_299722

/-- The subgraph of `G` induced on `S` is vertex-transitive. -/
def IsVertexTransitiveOn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u v : S, ∃ φ : G.induce S ≃g G.induce S, φ u = v

/-- Some simple graph has no maximal vertex-transitive induced subgraph. -/
theorem main : ∃ (V : Type) (G : SimpleGraph V), ∀ S : Set V, IsVertexTransitiveOn G S →
    ∃ T : Set V, S ⊂ T ∧ IsVertexTransitiveOn G T := by
  sorry

end OMA.S_mo_299722
