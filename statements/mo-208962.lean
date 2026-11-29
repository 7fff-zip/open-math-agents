import Mathlib

/-!
# Strongly minimal covers by independent sets

Source: https://mathoverflow.net/questions/208962
Credit: Sudharsan Rajendiran

Let `G = (V, E)` be a simple graph and `Ind(G)` the set of its independent vertex sets. A cover is
a family `K ⊆ Ind(G)` with `⋃ K = V`. A cover `M` is strongly minimal if `|M \ K| ≤ |K \ M|` (as
cardinals) for every cover `K`. The question asks whether every graph, finite or infinite, has a
strongly minimal cover; the answer is easily yes for finite graphs. The question has no conjectured
answer; we state the affirmative answer.

Conventions: vertex sets are arbitrary types `V : Type`, so infinite graphs of every cardinality in
`Type` are covered; cardinalities are `Cardinal.mk` of the set differences; independence is
Mathlib's `SimpleGraph.IsIndepSet`.
-/

namespace OMA.S_mo_208962

/-- `K` is a cover of `V(G)` by independent sets. -/
def IsIndepCover {V : Type} (G : SimpleGraph V) (K : Set (Set V)) : Prop :=
  (∀ s ∈ K, G.IsIndepSet s) ∧ ⋃₀ K = Set.univ

/-- `M` is a strongly minimal cover: `|M \ K| ≤ |K \ M|` for every cover `K`. -/
def IsStronglyMinimal {V : Type} (G : SimpleGraph V) (M : Set (Set V)) : Prop :=
  IsIndepCover G M ∧
    ∀ K : Set (Set V), IsIndepCover G K → Cardinal.mk ↥(M \ K) ≤ Cardinal.mk ↥(K \ M)

theorem main :
    ∀ (V : Type) (G : SimpleGraph V), ∃ M : Set (Set V), IsStronglyMinimal G M := by
  sorry

end OMA.S_mo_208962
