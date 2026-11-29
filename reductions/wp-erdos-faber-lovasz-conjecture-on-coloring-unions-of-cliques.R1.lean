import OMAStatements.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-!
# Erdős–Faber–Lovász: split off pairwise disjoint cliques

H1 is the case where the `k` cliques are pairwise vertex-disjoint. Then every vertex lies in
exactly one clique, two vertices are adjacent only if they lie in the same clique, and
numbering the vertices of each clique by `Fin k` is a proper `k`-colouring.
H2 is the remaining case: two of the cliques share a vertex.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1

open OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques

/-- The cliques are pairwise disjoint. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∀ i j, i ≠ j → Disjoint (C i) (C j)) →
    (unionGraph C).Colorable k

/-- The remaining case: two of the cliques share a vertex. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (k : ℕ) (C : Fin k → Finset V),
    (∀ i, (C i).card = k) →
    (∀ i j, i ≠ j → (C i ∩ C j).card ≤ 1) →
    (∀ v : V, ∃ i, v ∈ C i) →
    (∃ i j, i ≠ j ∧ ¬ Disjoint (C i) (C j)) →
    (unionGraph C).Colorable k

theorem main : H1 → H2 → type_of% @OMA.S_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques.main := by
  intro h1 h2 V _ k C hcard hint hcov
  by_cases h : ∀ i j, i ≠ j → Disjoint (C i) (C j)
  · exact h1 V k C hcard hint hcov h
  · push_neg at h
    obtain ⟨i, j, hij, hd⟩ := h
    exact h2 V k C hcard hint hcov ⟨i, j, hij, hd⟩

end OMA.R_wp_erdos_faber_lovasz_conjecture_on_coloring_unions_of_cliques_R1
