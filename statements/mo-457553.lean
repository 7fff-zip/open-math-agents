import Mathlib

/-!
# Does a critical graph have to be product-irreducible?

Source: https://mathoverflow.net/questions/457553
Credit: @petepp2

A finite simple graph `G = (V, E)` is (vertex-)critical if `χ(G ∖ {v}) < χ(G)` for every
`v ∈ V`, where `χ` is the chromatic number and `G ∖ {v}` is the graph obtained by deleting `v`
together with its edges.

Question: is there a vertex-critical graph `G` with `|V| > 1` and `G ≅ H₁ × H₂` for some graphs
`H₁, H₂`, where `×` is the categorical (tensor) product of graphs?

Formalization notes:
* `main` states the affirmative answer; a proof of `¬ main` answers the question no.
* The tensor product `H₁ × H₂` has vertex set `V₁ × V₂`, with `(a, b)` adjacent to `(a', b')`
  iff `a` is adjacent to `a'` in `H₁` and `b` is adjacent to `b'` in `H₂` (the product in the
  category of simple graphs and graph homomorphisms). Mathlib has no such construction, so it is
  defined below.
* Criticality is invariant under isomorphism, so instead of a graph isomorphic to `H₁ × H₂` the
  statement speaks of `H₁ × H₂` itself.
* `G` is finite, so `H₁` and `H₂` are finite as soon as `|V₁ × V₂| > 1` (both factors are then
  nonempty); they are taken with `Fintype` instances. Every finite graph is isomorphic to one on a
  type in `Type`, so quantifying over `V₁ V₂ : Type` loses nothing.
* `χ` is Mathlib's `SimpleGraph.chromaticNumber` (valued in `ℕ∞`, finite for finite graphs), and
  `G ∖ {v}` is the induced subgraph `G.induce {v}ᶜ`.
-/

namespace OMA.S_mo_457553

/-- The categorical (tensor) product of simple graphs: `(a, b) ~ (a', b')` iff `a ~ a'` in `H₁`
and `b ~ b'` in `H₂`. -/
def tensorProd {V₁ V₂ : Type} (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ × V₂) where
  Adj x y := H₁.Adj x.1 y.1 ∧ H₂.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => H₁.loopless.irrefl _ h.1⟩

/-- `G` is vertex-critical: deleting any vertex strictly lowers the chromatic number. -/
def IsVertexCritical {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ v : V, (G.induce ({v}ᶜ : Set V)).chromaticNumber < G.chromaticNumber

/-- MathOverflow 457553: there is a vertex-critical graph with more than one vertex that is the
tensor product of two graphs. -/
theorem main :
    ∃ (V₁ V₂ : Type) (_ : Fintype V₁) (_ : Fintype V₂)
      (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
      1 < Fintype.card (V₁ × V₂) ∧ IsVertexCritical (tensorProd H₁ H₂) := by
  sorry

end OMA.S_mo_457553
