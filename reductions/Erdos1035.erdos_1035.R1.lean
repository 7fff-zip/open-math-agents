import FormalConjectures.ErdosProblems.«1035»

-- Reduction Erdos1035.erdos_1035.R1 of Erdős Problem 1035
-- Credit: @Oceanswave

/-!
# Eventual-Dimension & Pure-`ℕ` Complementary-Degree Reduction of Erdős Problem 1035

Reduces Erdős Problem 1035 (`∃ c > 0, ∀ n, ∀ G on Fin (2^n), δ(G) > (1 - c) 2^n → Q_n ⊆ G`) into
two exact, lossless components:
1. `H1`: **Small-Dimension Vacuity & Pure-`ℕ` Complementary-Degree Bridge** — uses the loopless
   degree bound `G.degree v < 2 ^ n` (`SimpleGraph.degree_lt_card_verts`) to prove that setting
   `c = 1 / max K (2 ^ N)` makes the minimum-degree hypothesis vacuously false for all `n < N`,
   and translates `(G.degree v : ℝ) > (1 - c) * 2 ^ n` into the pure-`ℕ` complementary-degree
   bound `K * (2 ^ n - G.degree v) < 2 ^ n`.
2. `H2`: **Eventual Pure-`ℕ` Hypercube Containment Core** — eliminates `ℝ`, `c`, and all small
   dimensions `n < N`: there exist `K ≥ 1` and `N` such that for every `n ≥ N` and graph `G` on
   `Fin (2 ^ n)` with `∀ v, K * (2 ^ n - G.degree v) < 2 ^ n`, `G` contains `Q_n`.
-/

namespace OMA.R_Erdos1035_erdos_1035_R1

open scoped Classical

/-- Small-dimension vacuity and pure-`ℕ` complementary-degree bridge: eventual pure-`ℕ`
minimum-degree hypercube containment implies `Erdos1035.erdos_1035`. -/
def H1 : Prop :=
  (∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, K * (2 ^ n - G.degree v) < 2 ^ n) →
      (SimpleGraph.hypercube n).IsContained G) →
  ∃ c > (0 : ℝ), ∀ n : ℕ, ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
    (∀ v, (G.degree v : ℝ) > (1 - c) * 2 ^ n) →
    (SimpleGraph.hypercube n).IsContained G

/-- Eventual pure-`ℕ` hypercube containment core: there exist `K ≥ 1` and `N` such that for all
`n ≥ N` and every graph `G` on `Fin (2 ^ n)` satisfying `∀ v, K * (2 ^ n - G.degree v) < 2 ^ n`,
the `n`-dimensional hypercube `Q_n` embeds in `G`. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin (2 ^ n))) [DecidableRel G.Adj],
      (∀ v, K * (2 ^ n - G.degree v) < 2 ^ n) →
      (SimpleGraph.hypercube n).IsContained G

theorem main : H1 → H2 → type_of% @Erdos1035.erdos_1035 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1035_erdos_1035_R1
