import OMAStatements.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

/-!
# Non-edges vs. feedback edge sets: split off digraphs with no non-adjacent pairs

H1 is the case `γ(G) = 0`: every two distinct vertices are joined by an arc. Such a digraph
without directed cycles of length at most `3` is a tournament with no directed triangle, and
then it has no directed cycle at all: in a shortest cycle `c₀ → c₁ → c₂ → ⋯` of length at least
`4`, the arc between `c₀` and `c₂` either closes a directed triangle or shortcuts the cycle.
So `F = ∅` is a feedback edge set and `β(G) = 0 ≤ γ(G)/2`.
H2 is the remaining case: `G` has a pair of non-adjacent distinct vertices.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs

/-- Every two distinct vertices are joined by an arc. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    orderedNonEdges G = 0 →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

/-- The remaining case: some two distinct vertices are non-adjacent. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
    (∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c) →
    0 < orderedNonEdges G →
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2) ∧
      (∀ (m : ℕ) (c : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) c) ∧
      4 * F.card ≤ orderedNonEdges G

theorem main : H1 → H2 → type_of% @OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs.main := by
  intro h1 h2 V _ _ G _ hc
  rcases Nat.eq_zero_or_pos (orderedNonEdges G) with h | h
  · exact h1 V G hc h
  · exact h2 V G hc h

end OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R1
