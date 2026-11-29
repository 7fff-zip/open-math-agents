import FormalConjectures.ErdosProblems.«1032»

-- Reduction Erdos1032.erdos_1032.variants.five.R1 of Erdős Problem 1032 (5-critical)
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Edge-criticality and explicit `Fin 4`/`Fin 5` coloring reduction of Erdős Problem 1032 (5-critical)

For a finite graph `G : SimpleGraph (Fin n)` (`n ≥ 1`):
1. If every vertex has degree `≥ n / d` (`d ≥ 1`), then every vertex `v` has at least one incident
   edge `{v, w}`, so **edge-criticality automatically implies vertex-criticality**: any proper
   4-coloring of `G.deleteEdges {s(v, w)}` restricts to a proper 4-coloring of `G - v`.
2. Expressing `chromaticNumber = 5` and edge-criticality via explicit proper colorings into `Fin 4`
   and `Fin 5` and replacing `c * n ≤ G.minDegree` by `n ≤ d * deg(v)` eliminates `ℝ`, `Filter`,
   `ℕ∞`, `chromaticNumber`, `IsKCritical`, `IsCritical`, `IsCriticalEdge`, and `minDegree`.
-/

namespace OMA.R_Erdos1032_erdos_1032_variants_five_R1

open Filter
open scoped Classical

/-- Bridge: `minDegree ≥ 1` edge-to-vertex criticality implication and explicit `Fin 4`/`Fin 5`
colorings reduce `Erdos1032.erdos_1032.variants.five` to pure-`ℕ` edge-critical 5-chromatic graphs. -/
def H1 : Prop :=
  (∃ d : ℕ, 1 ≤ d ∧ ∀ N : ℕ, ∃ n : ℕ, max N 1 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, n ≤ d * (Finset.univ.filter fun w : Fin n => G.Adj v w).card) ∧
    (¬ ∃ f : Fin n → Fin 4, ∀ u v, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 5, ∀ u v, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 4, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y)) →
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in atTop,
    ∃ G : SimpleGraph (Fin n), Erdos1032.IsKCritical G 5 ∧ c * (n : ℝ) ≤ (G.minDegree : ℝ)

/-- Open core: there exists `d ≥ 1` such that for arbitrarily large `n ≥ 1`, there is a graph
`G` on `Fin n` with every vertex degree `≥ n / d` that is 5-colorable, not 4-colorable, and
becomes 4-colorable upon deleting any single edge. -/
def H2 : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ N : ℕ, ∃ n : ℕ, max N 1 ≤ n ∧ ∃ G : SimpleGraph (Fin n),
    (∀ v : Fin n, n ≤ d * (Finset.univ.filter fun w : Fin n => G.Adj v w).card) ∧
    (¬ ∃ f : Fin n → Fin 4, ∀ u v, G.Adj u v → f u ≠ f v) ∧
    (∃ f : Fin n → Fin 5, ∀ u v, G.Adj u v → f u ≠ f v) ∧
    (∀ u v : Fin n, G.Adj u v →
      ∃ f : Fin n → Fin 4, ∀ x y : Fin n, G.Adj x y → s(x, y) ≠ s(u, v) → f x ≠ f y)

theorem main : H1 → H2 → type_of% @Erdos1032.erdos_1032.variants.five :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1032_erdos_1032_variants_five_R1
