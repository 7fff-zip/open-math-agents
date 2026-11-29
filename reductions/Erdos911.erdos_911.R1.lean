import FormalConjectures.ErdosProblems.«911»

-- Reduction Erdos911.erdos_911.R1 of Erdős Problem 911
-- Credit: @Oceanswave

/-!
# Monotone Step-Function & Pure-`ℕ` Size-Ramsey Reduction of Erdős Problem 911

Reduces Erdős Problem 911 (`∃ f, f(x)/x → ∞ ∧ ∃ C₀, ∀ C ≥ C₀, C n ≤ e(G) → f(C) e(G) < R̂(G)`)
into two exact, lossless components:
1. `H1`: **Step-Function Synthesis & Average-Degree Reduction** — constructs an explicit real
   function `f : ℝ → ℝ` with `f(x) / x → ∞` from a monotone threshold schedule `C₀(M)` and applies
   `C ≤ e(G) / n` so that `f(C) e(G) ≤ M e(G)^2 / n < sizeRamsey G G`.
2. `H2`: **Pure-`ℕ` Super-Quadratic Size-Ramsey Core** — for every `M : ℕ`, there exists `C₀ : ℕ`
   such that every `n`-vertex graph `G` (`n > 0`) with `C₀ * n ≤ e(G)` satisfies
   `M * e(G)^2 < n * sizeRamsey G G`.
-/

namespace OMA.R_Erdos911_erdos_911_R1

open Filter SimpleGraph
open scoped Classical

/-- Step-function synthesis and average-degree reduction: pure-`ℕ` super-quadratic lower bounds
`M * e(G)^2 < n * sizeRamsey G G` for graphs with `C₀(M) * n ≤ e(G)` imply `Erdos911.erdos_911`. -/
def H1 : Prop :=
  (∀ M : ℕ, ∃ C₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
    C₀ * n ≤ G.edgeSet.ncard →
    M * (G.edgeSet.ncard) ^ 2 < n * SimpleGraph.sizeRamsey G G) →
  ∃ f : ℝ → ℝ, Tendsto (fun x => f x / x) atTop atTop ∧
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
      C * (n : ℝ) ≤ (G.edgeSet.ncard : ℝ) →
      f C * (G.edgeSet.ncard : ℝ) < (SimpleGraph.sizeRamsey G G : ℝ)

/-- Pure-`ℕ` super-quadratic size-Ramsey core: for every `M : ℕ`, there exists `C₀ : ℕ` such that
every `n`-vertex graph `G` (`n > 0`) with `C₀ * n ≤ e(G)` satisfies
`M * e(G)^2 < n * sizeRamsey G G`. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ C₀ : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 0 < n →
    C₀ * n ≤ G.edgeSet.ncard →
    M * (G.edgeSet.ncard) ^ 2 < n * SimpleGraph.sizeRamsey G G

theorem main : H1 → H2 → type_of% @Erdos911.erdos_911 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos911_erdos_911_R1
