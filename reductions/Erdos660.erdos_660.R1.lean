import FormalConjectures.ErdosProblems.«660»

-- Reduction Erdos660.erdos_660.R1 of Erdős Problem 660
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Reciprocal-Scale Reduction of Erdős Problem 660

Reduces Erdős Problem 660 (`∀ ε > 0, ∀ᶠ n, ∀ P : Finset ℝ³` polyhedron vertices of size `n`,
`(1 - ε) * (n / 2) ≤ distinctDistances P`) into two exact, lossless components:
1. `H1`: **Pure-`ℕ` Reciprocal-Scale & Division-Elimination Bridge** — picks `K = max 1 ⌈1 / ε⌉₊`
   so `1 - ε ≤ (K - 1) / K`, and lifts the pure-`ℕ` inequality
   `(K - 1) * n ≤ 2 * K * distinctDistances P` into `(1 - ε) * (n / 2) ≤ distinctDistances P`.
2. `H2`: **Pure-`ℕ` Polyhedron Distinct-Distances Core** — eliminates `ℝ`, `ε`, division, and
   `Filter.atTop`: for every `K ≥ 1`, there exists `N` such that every `n`-vertex convex polyhedron
   in `ℝ³` with `n ≥ N` satisfies `(K - 1) * n ≤ 2 * K * distinctDistances P`.
-/

namespace OMA.R_Erdos660_erdos_660_R1

open Filter
open scoped EuclideanGeometry Classical

/-- Pure-`ℕ` reciprocal-scale and division-elimination bridge: pure-`ℕ` bounds
`(K - 1) * n ≤ 2 * K * distinctDistances P` for all `K ≥ 1` imply `Erdos660.erdos_660`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (K - 1) * n ≤ 2 * K * distinctDistances P) →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (1 - ε) * ((n : ℝ) / 2) ≤ (distinctDistances P : ℝ)

/-- Pure-`ℕ` polyhedron distinct-distances core: for every `K ≥ 1`, there exists `N` such that
every `n`-vertex convex polyhedron `P ⊆ ℝ³` with `n ≥ N` satisfies
`(K - 1) * n ≤ 2 * K * distinctDistances P`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Finset ℝ³,
    P.card = n → Erdos660.IsPolyhedronVertices P →
    (K - 1) * n ≤ 2 * K * distinctDistances P

theorem main : H1 → H2 → type_of% @Erdos660.erdos_660 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos660_erdos_660_R1
