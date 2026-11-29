import FormalConjectures.ErdosProblems.«111»

-- Reduction Erdos111.erdos_111.R1 of Erdős Problem 111
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# 2-coloring monochromatic-edge reduction of Erdős Problem 111

For any finite vertex subset `S : Finset V` of size `n` in `G : SimpleGraph V`:
1. Every bipartite spanning subgraph `H ≤ G.induce S` admits a proper 2-coloring `f : S → Bool`,
   so every edge `{u, v}` of `G.induce S` with `f u = f v` must be deleted (`∈ G.edgeSet \ H.edgeSet`).
2. Counting ordered monochromatic adjacent pairs `(u, v) ∈ S × S` (twice each unordered edge),
   `2 * C * n < ((S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ f p.1 = f p.2).card` for every
   `f : V → Bool` forces `C * n < bipartiteDistance (G.induce S) ≤ hG G n`.

This eliminates `hG`, `sSup`, `bipartiteDistance`, `sInf`, `IsBipartite`, `edgeSet`, `Set.ncard`,
`ℝ`, and `Filter.Tendsto` completely.
-/

namespace OMA.R_Erdos111_erdos_111_R1

open Filter Cardinal SimpleGraph
open scoped Classical

/-- Bridge: 2-coloring monochromatic-edge lower bound on `bipartiteDistance` and `sSup` (`hG`)
elimination reduce `Erdos111.erdos_111` to finding `n`-vertex subsets `S` with `> 2 * C * n`
monochromatic ordered edges under every 2-coloring `f : V → Bool`. -/
def H1 : Prop :=
  (∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
    ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ S : Finset V, S.card = n ∧
        ∀ f : V → Bool, 2 * C * n < ((S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ f p.1 = f p.2).card) →
  ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
    Tendsto (fun n : ℕ => (Erdos111.hG G n : ℝ) / n) atTop atTop

/-- Open core: for every graph `G` with `chromaticCardinal = ℵ_ 1` and every `C : ℕ`, for all
sufficiently large `n`, there exists an `n`-vertex subset `S : Finset V` such that every
2-coloring `f : V → Bool` has more than `2 * C * n` monochromatic ordered edges in `S`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
    ∀ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ S : Finset V, S.card = n ∧
        ∀ f : V → Bool, 2 * C * n < ((S ×ˢ S).filter fun p => G.Adj p.1 p.2 ∧ f p.1 = f p.2).card

theorem main : H1 → H2 → type_of% @Erdos111.erdos_111 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos111_erdos_111_R1
