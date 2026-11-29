import Mathlib

/-!
# Edges minus 4-cliques when every edge lies in a 4-clique

Source: https://mathoverflow.net/questions/58128
Credit: @jarrettbranch

For a graph on `n` vertices in which every edge is contained in a `4`-clique, the asker's best
construction (a complete bipartite graph with equal parts plus a matching in each part) gives
`#edges - #4-cliques = (3 + o(1)) n^2 / 16`, and *my guess is that this is best possible*; the
asker can only prove an upper bound `≈ 0.232441 n^2`.

Conventions:
* Graphs are simple graphs on `Fin n`; `#4-cliques` is `(G.cliqueFinset 4).card`.
* `main` states the guess, as an upper bound: for every `ε > 0`, for all large `n`, every such graph
  has `#edges - #4-cliques ≤ (3/16 + ε) n^2`.
-/

namespace OMA.S_mo_58128

/-- The guess of mo-58128. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    ∀ [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → ∃ s ∈ G.cliqueFinset 4, u ∈ s ∧ v ∈ s) →
    ((G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card) ≤ (3 / 16 + ε) * n ^ 2 := by
  sorry

end OMA.S_mo_58128
