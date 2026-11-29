import OMAStatements.S_opg_chords_of_longest_cycles

-- Reduction opg-chords-of-longest-cycles.R1 of Chords of longest cycles
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_chords_of_longest_cycles_R1

open OMA.S_opg_chords_of_longest_cycles

/-- Cubic case (known): every longest cycle of a 3-connected cubic graph has a chord.
C. Thomassen, Chords of longest cycles in cubic graphs, J. Combin. Theory Ser. B 71 (1997) 211-214. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 3 →
    (∀ v : V, (G.neighborSet v).ncard = 3) →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c → HasChord c

/-- Non-cubic case (open): a 3-connected graph with some vertex of degree other than 3
(hence of degree at least 4, since 3-connected graphs have minimum degree at least 3). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsKConnected G 3 →
    (∃ v : V, (G.neighborSet v).ncard ≠ 3) →
    ∀ (u : V) (c : G.Walk u u), IsLongestCycle c → HasChord c

theorem main : H1 → H2 → type_of% @OMA.S_opg_chords_of_longest_cycles.main := by
  intro h1 h2 V _ G hG u c hc
  by_cases h : ∀ v : V, (G.neighborSet v).ncard = 3
  · exact h1 V G hG h u c hc
  · push_neg at h
    exact h2 V G hG h u c hc

end OMA.R_opg_chords_of_longest_cycles_R1
