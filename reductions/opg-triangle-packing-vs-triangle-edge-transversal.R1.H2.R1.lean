import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1

/-!
# Tuza's bound for `ν ≥ 2`: split off graphs whose triangles are pairwise edge-disjoint

H1 is the case where any two distinct triangles of `G` share at most one vertex. Then the family
of all triangles is itself an edge-disjoint packing, so there are at most `k` triangles, and
deleting one edge from each leaves a triangle-free graph with at most `k ≤ 2k` deletions.
H2 is the remaining case: two triangles of `G` share an edge.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1

/-- Graphs in which any two distinct triangles are edge-disjoint. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
        (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k) →
    (∀ t s : Finset V, G.IsNClique 3 t → G.IsNClique 3 s → t ≠ s → (t ∩ s).card ≤ 1) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

/-- The remaining case: two distinct triangles of `G` share an edge. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k →
    (∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
        (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (t ∩ s).card ≤ 1) → T.card ≤ k) →
    (∃ t s : Finset V, G.IsNClique 3 t ∧ G.IsNClique 3 s ∧ t ≠ s ∧ 1 < (t ∩ s).card) →
    ∃ S : Finset (Sym2 V), S.card ≤ 2 * k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3

theorem main : H1 → H2 → OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1.H2 := by
  intro h1 h2 V _ _ G k hk hP
  by_cases h : ∀ t s : Finset V, G.IsNClique 3 t → G.IsNClique 3 s → t ≠ s → (t ∩ s).card ≤ 1
  · exact h1 V G k hk hP h
  · push_neg at h
    exact h2 V G k hk hP h

end OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1_H2_R1
