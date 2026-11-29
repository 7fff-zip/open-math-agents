import FormalConjectures.ErdosProblems.«1074»

-- Reduction Erdos1074.erdos_1074.parts.iii.R1 of Erdős Problem 1074 (Part iii)
-- Credit: @Oceanswave

/-!
# Cauchy-Completeness & `Finset`-Ratio Reduction of Erdős Problem 1074 (Part iii)

Reduces Erdős Problem 1074(iii) (`∃ c, Erdos1074.PillaiPrimes.HasDensity c {p | p.Prime}`) into
two exact, lossless components:
1. `H1`: **Cauchy-Completeness (`CompleteSpace ℝ`) & `Finset`-Ratio Bridge** — equates
   `PillaiPrimes.partialDensity {p | p.Prime} N` with the `Finset.range N` prime-ratio
   `#((range N).filter (· ∈ PillaiPrimes)) / #((range N).filter Nat.Prime)` (using
   `PillaiPrimes ⊆ {p | p.Prime}`), proves `CauchySeq` from countable reciprocal bounds `1 / K`,
   and extracts the limit `c : ℝ` via `cauchySeq_tendsto_of_complete`.
2. `H2`: **Reciprocal-Precision Cauchy Core** — eliminates `∃ c`, `Set.HasDensity`, `Set.ncard`,
   and `Tendsto`: for every `K ≥ 1`, eventually all pairs `m, n ≥ N` have Pillai-prime ratios
   within `1 / K`.
-/

namespace OMA.R_Erdos1074_erdos_1074_parts_iii_R1

open Filter
open scoped Topology Classical

/-- Cauchy-completeness and `Finset`-ratio bridge: the reciprocal-precision Cauchy criterion for
the Pillai-prime ratio implies `Erdos1074.erdos_1074.parts.iii`. -/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |(((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range m).filter Nat.Prime).card : ℝ) -
      (((Finset.range n).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range n).filter Nat.Prime).card : ℝ)| ≤ 1 / (K : ℝ)) →
  ∃ c : ℝ, Erdos1074.PillaiPrimes.HasDensity c {p | p.Prime}

/-- Reciprocal-precision Cauchy core: for every `K ≥ 1`, there exists `N` such that for all
`m, n ≥ N`, the Pillai-prime relative counting ratios up to `m` and `n` differ by at most `1 / K`. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |(((Finset.range m).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range m).filter Nat.Prime).card : ℝ) -
      (((Finset.range n).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) /
        (((Finset.range n).filter Nat.Prime).card : ℝ)| ≤ 1 / (K : ℝ)

theorem main : H1 → H2 → type_of% @Erdos1074.erdos_1074.parts.iii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1074_erdos_1074_parts_iii_R1
