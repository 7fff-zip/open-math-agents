import FormalConjectures.ErdosProblems.«82»

-- Reduction Erdos82.erdos_82.R1 of Erdős Problem 82
-- Credit: @Oceanswave

/-!
# Dyadic-Scale Vertex-Subset Reduction of Erdős Problem 82

Reduces Erdős Problem 82 (`F(n) / log n → ∞`, where `F(n)` is the largest integer such that every
`n`-vertex graph contains a regular induced subgraph on at least `F(n)` vertices) into two exact,
lossless components:
1. `H1`: **Dyadic-Scale Monotonicity & Subgraph Bridge** — if for every `M : ℕ`, eventually in `k`
   every graph on `Fin (2 ^ k)` has a `d`-regular induced vertex subset `S : Finset (Fin (2 ^ k))`
   of size `≥ M * k`, then `F(n) / log n → ∞`.
2. `H2`: **Dyadic-Scale Regular Induced Vertex-Subset Core** — the elementary `Finset` statement
   on powers of two `2 ^ k`.
-/

namespace OMA.R_Erdos82_erdos_82_R1

open Filter SimpleGraph
open scoped Classical

/-- Dyadic-scale monotonicity and vertex-subset bridge: linear-in-`k` regular induced vertex
subsets in all graphs on `2 ^ k` vertices imply `Erdos82.F n / Real.log n → ∞`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)),
      ∃ S : Finset (Fin (2 ^ k)),
        M * k ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d) →
  Tendsto (fun n : ℕ => (Erdos82.F n : ℝ) / Real.log (n : ℝ)) atTop atTop

/-- Dyadic-scale regular induced vertex-subset core: for every `M : ℕ`, for all sufficiently large
`k`, every graph on `2 ^ k` vertices contains a subset `S` of at least `M * k` vertices whose
induced subgraph is regular. -/
def H2 : Prop :=
  ∀ M : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ G : SimpleGraph (Fin (2 ^ k)),
      ∃ S : Finset (Fin (2 ^ k)),
        M * k ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter (fun v => G.Adj u v)).card = d

theorem main : H1 → H2 → type_of% @Erdos82.erdos_82 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos82_erdos_82_R1
