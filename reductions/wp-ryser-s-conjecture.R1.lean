import OMAStatements.S_wp_ryser_s_conjecture

/-!
# Ryser's conjecture: split off hypergraphs whose edges are pairwise disjoint

H1 is the case where the edges of the `r`-partite hypergraph are pairwise disjoint. Then the
whole edge set is a matching `M = H`, and one vertex from each edge (say its vertex in part 0)
is a cover of size at most `|H| ≤ (r - 1)|M|`.
H2 is the remaining case: two distinct edges meet.
-/

-- Credit: @dogaozden

namespace OMA.R_wp_ryser_s_conjecture_R1

/-- The edges are pairwise disjoint. -/
def H1 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)),
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

/-- The remaining case: two distinct edges meet. -/
def H2 : Prop :=
  ∀ (r : ℕ), 2 ≤ r → ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin r)
    (H : Finset (Finset V)),
    (∀ e ∈ H, ∀ i : Fin r, ∃! v, v ∈ e ∧ part v = i) →
    (∃ e ∈ H, ∃ f ∈ H, e ≠ f ∧ ¬ Disjoint e f) →
      ∃ T : Finset V, (∀ e ∈ H, (e ∩ T).Nonempty) ∧
        ∃ M ⊆ H, (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧ T.card ≤ (r - 1) * M.card

theorem main : H1 → H2 → type_of% @OMA.S_wp_ryser_s_conjecture.main := by
  intro h1 h2 r hr V _ _ part H hH
  by_cases h : ∀ e ∈ H, ∀ f ∈ H, e ≠ f → Disjoint e f
  · exact h1 r hr V part H hH h
  · push_neg at h
    obtain ⟨e, he, f, hf, hef, hd⟩ := h
    exact h2 r hr V part H hH ⟨e, he, f, hf, hef, hd⟩

end OMA.R_wp_ryser_s_conjecture_R1
