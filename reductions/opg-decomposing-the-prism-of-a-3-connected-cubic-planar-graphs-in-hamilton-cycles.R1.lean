import OMAStatements.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

-- Reduction opg-decomposing-the-prism-of-a-3-connected-cubic-planar-graphs-in-hamilton-cycles.R1 of Hamilton decomposition of prisms over 3-connected cubic planar graphs
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1

open SimpleGraph
open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

/-- The Hamiltonian case: the conjecture for 3-connected cubic planar graphs `G` that
themselves have a Hamilton cycle `C`. Then `G` is `C` plus a perfect matching, and the prism is
two copies of `C`, two copies of the matching and the rungs, so explicit constructions are
available; Alspach and Rosenfeld (Graphs Combin. 2 (1986) 1-8) treat prisms over simple
3-polytopes along these lines. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → G.IsHamiltonian →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

/-- The non-Hamiltonian case (e.g. the Tutte graph): the conjecture for 3-connected cubic
planar graphs with no Hamilton cycle. Here the prism is still Hamiltonian (Paulraja 1993;
Bilinski, Jackson, Ma, Yu 2011), and this is the hard remaining step. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsKVertexConnected G 3 → G.IsRegularOfDegree 3 → IsPlanar G → ¬ G.IsHamiltonian →
      HasHamiltonDecomposition (G □ (⊤ : SimpleGraph (Fin 2)))

theorem main : H1 → H2 → type_of% @OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles.main := by
  intro h1 h2 V _ _ G _ hc hr hp
  by_cases hh : G.IsHamiltonian
  · exact h1 V G hc hr hp hh
  · exact h2 V G hc hr hp hh

end OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R1
