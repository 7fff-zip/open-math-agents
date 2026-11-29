import Mathlib

/-!
# A Conjecture About Directed Graphs that are the Union of Two Trees

Source: https://mathoverflow.net/questions/98899
Credit: @marcusbuffett

Let `D = (V, E)` be a directed graph that is the union of two edge-disjoint spanning trees.
Suppose there is no subset `X` of vertices with precisely one edge from `X` to its complement
and precisely one edge from the complement to `X`. Is it true that `E` contains a spanning tree
`T` such that `E \ T` is also a spanning tree and reversing the orientation of every edge of `T`
gives a strongly connected digraph?

Conventions, following the asker's clarification in the comments: the trees are not rooted, and
their edges are directed arbitrarily, so "spanning tree" refers to the underlying undirected
graph. A digraph is given by its finite set of arcs `E ⊆ V × V`. A set `T` of arcs is a spanning
tree when its underlying undirected graph is connected and `T` has `|V| - 1` arcs; on `|V|`
vertices this is equivalent to being a spanning tree.
-/

namespace OMA.S_mo_98899

/-- The underlying undirected graph of the arc set `T` connects all vertices. -/
def UndirConnected {V : Type} (T : Finset (V × V)) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun a b => (a, b) ∈ T ∨ (b, a) ∈ T) u v

/-- The arc set `T` forms a spanning tree of the vertex set (orientations ignored). -/
def IsSpanningTree {V : Type} [Fintype V] (T : Finset (V × V)) : Prop :=
  UndirConnected T ∧ T.card + 1 = Fintype.card V

/-- The digraph obtained from `E` by reversing the arcs of `T ⊆ E` is strongly connected. -/
def StrongAfterReversing {V : Type} (E T : Finset (V × V)) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun a b => ((a, b) ∈ E ∧ (a, b) ∉ T) ∨ (b, a) ∈ T) u v

theorem main : ∀ (V : Type) [Fintype V] [DecidableEq V] (E : Finset (V × V)),
    (∃ T₁ T₂ : Finset (V × V), Disjoint T₁ T₂ ∧ T₁ ∪ T₂ = E ∧
      IsSpanningTree T₁ ∧ IsSpanningTree T₂) →
    (¬ ∃ X : Finset V,
      (E.filter (fun e => e.1 ∈ X ∧ e.2 ∉ X)).card = 1 ∧
      (E.filter (fun e => e.1 ∉ X ∧ e.2 ∈ X)).card = 1) →
    ∃ T ⊆ E, IsSpanningTree T ∧ IsSpanningTree (E \ T) ∧ StrongAfterReversing E T := by
  sorry

end OMA.S_mo_98899
