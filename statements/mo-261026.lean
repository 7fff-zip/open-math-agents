import Mathlib

/-!
# Cubic graphs, unfriendly partitions and Hamiltonicity

Source: https://mathoverflow.net/questions/261026

Question (MathOverflow 261026). A 2-colouring of a graph is unfriendly if every vertex has at
least as many neighbours of the opposite colour as of its own colour. A cubic graph is
imbalanced if it has an unfriendly colouring whose two colour classes have different sizes.
Is every cubic non-Hamiltonian graph imbalanced?

A comment on the thread answers no without further hypotheses (such as planarity or
2-edge-connectivity): two blocks joined by a bridge give a cubic non-Hamiltonian graph all of
whose unfriendly colourings are balanced.

Conventions: graphs are `SimpleGraph (Fin n)` with decidable adjacency; cubic means every
vertex has degree 3; Hamiltonian is Mathlib's `SimpleGraph.IsHamiltonian`; a colouring is a map
`Fin n → Bool`.
-/

namespace OMA.S_mo_261026

/-- `c` is unfriendly: every vertex has at least as many neighbours of the other colour as of
its own colour. -/
def Unfriendly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (c : Fin n → Bool) :
    Prop :=
  ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w = c v)).card ≤
    (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card

/-- `G` is imbalanced: it has an unfriendly colouring with colour classes of different sizes. -/
def Imbalanced {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ c : Fin n → Bool, Unfriendly G c ∧
    (Finset.univ.filter (fun v => c v = true)).card ≠
      (Finset.univ.filter (fun v => c v = false)).card

/-- Not every cubic non-Hamiltonian graph is imbalanced. -/
theorem main :
    ¬ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) → ¬ G.IsHamiltonian → Imbalanced G := by
  sorry

end OMA.S_mo_261026
