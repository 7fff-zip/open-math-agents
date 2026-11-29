import OMAReductions.R_opg_behzads_conjecture_R2

/-!
# Total colouring for `Δ ≥ 6`: split off graphs with a dominating vertex

H1 is the case `|V| ≤ Δ + 1`, i.e. some vertex is adjacent to all others, so `G` is a spanning
subgraph of the complete graph `K_n` with `n = Δ + 1`. Then `G` inherits the classical total
colouring of a complete graph on `ℤ/m` for odd `m ∈ {Δ + 1, Δ + 2}`: vertex `i` gets `2i` and
edge `ij` gets `i + j`. H2 is the remaining case `|V| ≥ Δ + 2`.
-/

-- Credit: @dogaozden

namespace OMA.R_opg_behzads_conjecture_R2_H2_R1

open OMA.S_opg_behzads_conjecture

/-- Graphs with `Δ ≥ 6` and a vertex adjacent to every other vertex. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ G.maxDegree → Fintype.card V ≤ G.maxDegree + 1 →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        IsTotalColoring G cv ce

/-- The remaining case: `Δ ≥ 6` and no vertex adjacent to all others. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ G.maxDegree → G.maxDegree + 1 < Fintype.card V →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2.H2 := by
  intro h1 h2 V _ G _ hΔ
  by_cases h : Fintype.card V ≤ G.maxDegree + 1
  · exact h1 V G hΔ h
  · exact h2 V G hΔ (by omega)

end OMA.R_opg_behzads_conjecture_R2_H2_R1
