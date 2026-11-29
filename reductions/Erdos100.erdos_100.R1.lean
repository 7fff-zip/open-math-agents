import FormalConjectures.ErdosProblems.«100»

-- Reduction Erdos100.erdos_100.R1 of Erdős Problem 100
-- Credit: @Oceanswave

/-!
# Explicit Pairwise-Distance & Integer-Scale Reduction of Erdős Problem 100

Reduces Erdős Problem 100 (`∃ C > 0, ∀ᶠ n, ∀ A : Finset ℝ²` with `|A| = n` and separated distances,
`Metric.diam A > C * n`) into two exact, lossless components:
1. `H1`: **Finite-Set Diameter Realization & Integer-Scale Bridge** — lifts an explicit witness
   pair `p, q ∈ A` with `(n : ℝ) < (K : ℝ) * dist p q` into `Metric.diam (A : Set ℝ²) > (1 / K) * n`
   using `Metric.dist_le_diam_of_mem` and boundedness of finite sets.
2. `H2`: **Explicit Witness-Pair Linear-Spread Core** — eliminates `Metric.diam`, `C : ℝ`, and
   `Filter.atTop`: there exist `K ≥ 1` and `N` such that every `n`-point distance-separated set
   `A ⊆ ℝ²` (`n ≥ N`) contains two points `p, q ∈ A` with `(n : ℝ) < (K : ℝ) * dist p q`.
-/

namespace OMA.R_Erdos100_erdos_100_R1

open Set Metric Filter Real
open scoped EuclideanGeometry Classical

/-- Finite-set diameter realization and integer-scale bridge: existence of `p, q ∈ A` with
`(n : ℝ) < (K : ℝ) * dist p q` implies `Erdos100.erdos_100`. -/
def H1 : Prop :=
  (∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ∃ p ∈ A, ∃ q ∈ A, (n : ℝ) < (K : ℝ) * dist p q) →
  ∃ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    Metric.diam (A : Set ℝ²) > C * n

/-- Explicit witness-pair linear-spread core: there exist `K ≥ 1` and `N` such that for every
`n ≥ N` and every `n`-point distance-separated set `A ⊆ ℝ²`, there exist `p, q ∈ A` with
`(n : ℝ) < (K : ℝ) * dist p q`. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n → ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ∃ p ∈ A, ∃ q ∈ A, (n : ℝ) < (K : ℝ) * dist p q

theorem main : H1 → H2 → type_of% @Erdos100.erdos_100 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos100_erdos_100_R1
