import Mathlib

/-!
# Non-stabilizing parallel chip-firing games

Source: arXiv:2408.10508
Credit: @jarrettbranch

In a parallel chip-firing game on a graph `G = (V, E)`, at each step every vertex holding at least
as many chips as its degree fires, sending one chip to each neighbour. The game is eventually
periodic; `T` is its eventual period. The paper conjectures: *all parallel chip-firing games with
2|E| - |V| < |σ| < 2|E| have T = 2 and thus activity 1/2*, where `|σ|` is the number of chips.

Conventions:
* `G` is a finite connected simple graph; a configuration is `σ : V → ℕ`.
* One step: `σ'(v) = σ(v) - deg(v)·[v fires] + #{neighbours of v that fire}`, where `v` fires iff
  `deg(v) ≤ σ(v)`.
* "`T = 2`" is stated as: some iterate `σ_t` has `σ_{t+2} = σ_t` and `σ_{t+1} ≠ σ_t`. (Such a `t`
  lies on the eventual cycle, whose minimal period is then exactly `2`.)
-/

namespace OMA.S_arxiv_2408_10508

variable {V : Type} [Fintype V] [DecidableEq V]

/-- One step of parallel chip-firing. -/
def step (G : SimpleGraph V) [DecidableRel G.Adj] (σ : V → ℕ) : V → ℕ := fun v =>
  σ v - (if G.degree v ≤ σ v then G.degree v else 0) +
    ((G.neighborFinset v).filter fun w => G.degree w ≤ σ w).card

/-- The conjecture of arXiv:2408.10508. -/
theorem main : ∀ (G : SimpleGraph V) [DecidableRel G.Adj], G.Connected → ∀ σ : V → ℕ,
    2 * G.edgeFinset.card - Fintype.card V < ∑ v, σ v → ∑ v, σ v < 2 * G.edgeFinset.card →
    ∃ t : ℕ, (step G)^[t + 2] σ = (step G)^[t] σ ∧ (step G)^[t + 1] σ ≠ (step G)^[t] σ := by
  sorry

end OMA.S_arxiv_2408_10508
