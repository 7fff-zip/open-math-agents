import FormalConjectures.ErdosProblems.«1072»

-- Reduction Erdos1072.erdos_1072.parts.ii.R1 of Erdős Problem 1072 (Part ii)
-- Credit: @Oceanswave

/-!
# Relative-Prime-Density-1 Diagonalization Reduction of Erdős Problem 1072 (Part ii)

Reduces Erdős Problem 1072(ii) (`∃ P ⊆ Primes, P.HasDensity 1 Primes ∧ f p / p → 0` on `P`) into
two exact, lossless components via relative-density-1 diagonalization:
1. `H1`: **Pure-`ℕ` Relative-Prime-Density Diagonalization Bridge** — constructs a monotone
   threshold schedule `T : ℕ → ℕ`, block index `blk n = Nat.findGreatest (fun k => T k ≤ n) n`,
   and prime subset `P := {p | p.Prime ∧ blk p * f p ≤ p}`, proving `P.HasDensity 1 {p | p.Prime}`
   and `Tendsto (fun p => (f p / p : ℝ)) (atTop ⊓ 𝓟 P) (𝓝 0)` from relative-density-0 bounds on
   the exceptional prime sets `{p < N | p.Prime ∧ p < K * f p}`.
2. `H2`: **Pure-`ℕ` Exceptional-Prime Relative-Density-Zero Core** — eliminates `∃ P`,
   `Set.HasDensity`, `ℝ`, `Tendsto`, `Filter.inf`, and `Filter.principal`: for all `K, D ≥ 1`,
   eventually `D * #{p < N | p.Prime ∧ p < K * f p} ≤ #{p < N | p.Prime}`.
-/

namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R1

open Nat Filter Finset Set
open scoped Topology Classical

/-- Pure-`ℕ` relative-prime-density diagonalization bridge: relative-density-0 bounds on every
exceptional prime set `{p < N | p.Prime ∧ p < K * f p}` imply `Erdos1072.erdos_1072.parts.ii`. -/
def H1 : Prop :=
  (∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    D * ((Finset.range N).filter (fun p => p.Prime ∧ p < K * Erdos1072.f p)).card ≤
      ((Finset.range N).filter Nat.Prime).card) →
  ∃ (P : Set ℕ), P ⊆ {p | p.Prime} ∧ P.HasDensity 1 {p | p.Prime} ∧
    Tendsto (fun p => (Erdos1072.f p / p : ℝ)) (atTop ⊓ principal P) (𝓝 0)

/-- Pure-`ℕ` exceptional-prime relative-density-zero core: for all `K, D ≥ 1`, for all
sufficiently large `N`, `D * #{p < N | p.Prime ∧ p < K * f p} ≤ #{p < N | p.Prime}`. -/
def H2 : Prop :=
  ∀ K D : ℕ, 1 ≤ K → 1 ≤ D → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    D * ((Finset.range N).filter (fun p => p.Prime ∧ p < K * Erdos1072.f p)).card ≤
      ((Finset.range N).filter Nat.Prime).card

theorem main : H1 → H2 → type_of% @Erdos1072.erdos_1072.parts.ii := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1072_erdos_1072_parts_ii_R1
