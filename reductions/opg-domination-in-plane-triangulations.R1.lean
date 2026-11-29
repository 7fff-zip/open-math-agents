import OMAStatements.S_opg_domination_in_plane_triangulations

-- Reduction opg-domination-in-plane-triangulations.R1 of Domination in plane triangulations
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Case split on the maximum degree of the triangulation.

namespace OMA.R_opg_domination_in_plane_triangulations_R1

open OMA.S_opg_domination_in_plane_triangulations

/-- The Matheson-Tarjan n/4 bound for large triangulations of maximum degree at most 6.
Known: E. King and M. Pelsmajer, Dominating sets in plane triangulations,
Discrete Mathematics 310 (2010), 2221-2230. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsTriangulation G → (∀ v, (G.neighborSet v).ncard ≤ 6) →
      ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V

/-- The remaining open case: large triangulations having a vertex of degree at least 7. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → IsTriangulation G → (∃ v, 7 ≤ (G.neighborSet v).ncard) →
      ∃ S : Finset V, IsDominatingSet G S ∧ 4 * S.card ≤ Fintype.card V

theorem main : H1 → H2 → type_of% @OMA.S_opg_domination_in_plane_triangulations.main := by
  rintro ⟨N1, h1⟩ ⟨N2, h2⟩
  refine ⟨max N1 N2, ?_⟩
  intro V _ G hN hT
  by_cases hd : ∀ v, (G.neighborSet v).ncard ≤ 6
  · exact h1 V G (le_trans (le_max_left _ _) hN) hT hd
  · push_neg at hd
    obtain ⟨v, hv⟩ := hd
    exact h2 V G (le_trans (le_max_right _ _) hN) hT ⟨v, hv⟩

end OMA.R_opg_domination_in_plane_triangulations_R1
