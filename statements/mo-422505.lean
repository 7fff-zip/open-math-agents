import Mathlib

/-!
# MathOverflow 422505: Strongly minimal covers for clique hypergraphs of graphs

Source: https://mathoverflow.net/questions/422505
Credit: Sudharsan Rajendiran

For a graph `G` on `V`, `Cliq(G)` is the family of sets `e ⊆ V` whose distinct elements are pairwise
adjacent. A cover is a subfamily `C ⊆ Cliq(G)` with `⋃ C = V`; it is strongly minimal if
`|C \ D| ≤ |D \ C|` for every cover `D`. The question asks for a graph whose clique hypergraph has no
strongly minimal cover. We state that such a graph exists.

Conventions: `|·|` is cardinality (`Cardinal.mk`), since for finite graphs a cover of least size is
strongly minimal and an example must be infinite; cliques may be infinite and include the empty set.
-/

namespace OMA.S_mo_422505

/-- `C` is a cover of the clique hypergraph of `G`: a family of cliques whose union is `V`. -/
def IsCover {V : Type} (G : SimpleGraph V) (C : Set (Set V)) : Prop :=
  (∀ e ∈ C, G.IsClique e) ∧ ⋃₀ C = Set.univ

/-- `C` is a strongly minimal cover: `|C \ D| ≤ |D \ C|` for every cover `D`. -/
def IsStronglyMinimal {V : Type} (G : SimpleGraph V) (C : Set (Set V)) : Prop :=
  IsCover G C ∧ ∀ D : Set (Set V), IsCover G D → Cardinal.mk ↥(C \ D) ≤ Cardinal.mk ↥(D \ C)

theorem main :
    ∃ (V : Type) (G : SimpleGraph V), ¬ ∃ C : Set (Set V), IsStronglyMinimal G C := by
  sorry

end OMA.S_mo_422505
