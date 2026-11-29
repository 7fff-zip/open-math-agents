import OMAStatements.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices

/-!
# Conway's thrackle conjecture: split off graphs of maximum degree at most 2

H1 is the case where every vertex has at most two neighbours (disjoint unions of paths and
cycles). By the handshake lemma `2|E| = Σ deg v ≤ 2|V|`, so `|E| ≤ |V|` for such graphs,
thrackle or not. H2 is the remaining case: some vertex has degree at least 3.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1

open OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices

/-- Every vertex has at most two neighbours. -/
def H1 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G →
    (∀ v, (G.neighborSet v).ncard ≤ 2) →
    G.edgeSet.ncard ≤ Nat.card V

/-- The remaining case: some vertex has at least three neighbours. -/
def H2 : Prop :=
  ∀ (V : Type) [Finite V] (G : SimpleGraph V), IsThrackle G →
    (∃ v, 2 < (G.neighborSet v).ncard) →
    G.edgeSet.ncard ≤ Nat.card V

theorem main : H1 → H2 → type_of% @OMA.S_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices.main := by
  intro h1 h2 V _ G hT
  by_cases h : ∀ v, (G.neighborSet v).ncard ≤ 2
  · exact h1 V G hT h
  · push_neg at h
    exact h2 V G hT h

end OMA.R_wp_conway_s_thrackle_conjecture_that_thrackles_cannot_have_more_edges_than_vertices_R1
