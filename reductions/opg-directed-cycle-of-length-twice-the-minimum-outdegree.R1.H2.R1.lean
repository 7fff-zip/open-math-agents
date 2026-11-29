import OMAReductions.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1

/-!
# Thomassé's conjecture for non-tournaments: split off minimum outdegree at most 1

H1 is the case `k ≤ 1`: for `k = 0` a single vertex is a path of length 0, and for `k = 1`
following two out-arcs from any vertex gives a path `v₀ → v₁ → v₂` whose vertices are distinct
because an oriented graph has no loops and no 2-cycles. H2 is the remaining case `k ≥ 2`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1

open OMA.S_opg_directed_cycle_of_length_twice_the_minimum_outdegree

/-- Minimum outdegree bound `k ≤ 1`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → k ≤ 1 → HasDirectedPathOfLength G (2 * k)

/-- The remaining case `k ≥ 2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (k : ℕ),
    IsOriented G → (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    (∀ v, k ≤ outdegree G v) → 2 ≤ k → HasDirectedPathOfLength G (2 * k)

theorem main : H1 → H2 →
    OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1.H2 := by
  intro h1 h2 V _ _ G _ k hO hne hk
  by_cases h : k ≤ 1
  · exact h1 V G k hO hne hk h
  · exact h2 V G k hO hne hk (by omega)

end OMA.R_opg_directed_cycle_of_length_twice_the_minimum_outdegree_R1_H2_R1
