import FormalConjectures.Wikipedia.TuzaConjecture

/-!
# Tuza's conjecture: split off graphs whose triangles are pairwise edge-disjoint

H1 is the case where the set of all triangles of `G` is itself a triangle packing (every edge lies
in at most one triangle). Then `ν(G)` is the number of triangles, and one edge from each triangle
is a cover, so `τ(G) ≤ ν(G)`.
H2 is the open case where two triangles share an edge.
-/

-- Credit: @dogaozden

namespace OMA.R_TuzaConjecture_tuza_conjecture_R2

open TuzaConjecture

/-- All triangles of `G` are pairwise edge-disjoint. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsTrianglePacking G {t | G.IsNClique 3 t} →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

/-- The open case: some two triangles of `G` share an edge. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), ¬ IsTrianglePacking G {t | G.IsNClique 3 t} →
    triangleCoverNumber G ≤ 2 * trianglePackingNumber G

theorem main : H1 → H2 → type_of% @TuzaConjecture.tuza_conjecture := by
  intro h1 h2 V _ G
  by_cases h : IsTrianglePacking G {t | G.IsNClique 3 t}
  · exact h1 V G h
  · exact h2 V G h

end OMA.R_TuzaConjecture_tuza_conjecture_R2
