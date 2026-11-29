import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1

/-!
# Dyadic geometric-grid reduction for cofinal logarithmic saving with implicit constant (`Erdos142.R4.H1.R7.H2.R1.H2.R2`)

`OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H2` asks, for every `K`, for some `k ≥ K`
and constants `C > 0, ε > 0` such that
`(r k N : ℝ) ≤ C * (N : ℝ) / log (N : ℝ) ^ (1 + ε)` eventually as `N → ∞`.

By monotonicity of `r k` in `N`, interpolating every integer `N` by the next power of two
`2 ^ (Nat.log 2 N + 1) ≤ 2 * N` reduces this bound to the dyadic sequence `N = 2 ^ j` (`H2`),
absorbing the factor `2 * (log 2) ^ (1 + ε)` cleanly into the multiplicative constant `C`:
1. `H1`: Any eventual dyadic bound `r k (2 ^ j) ≤ C * 2 ^ j / j ^ (1 + ε)` (`C > 0, ε > 0`)
   implies `r k N ≤ C' * N / (log N) ^ (1 + ε)` for `C' = 2 * C * (log 2) ^ (1 + ε)` and all large `N`.
2. `H2`: For every `K`, there exist `k ≥ K`, `C > 0`, and `ε > 0` such that
   `r k (2 ^ j) ≤ C * 2 ^ j / j ^ (1 + ε)` eventually as `j → ∞`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2

open Erdos142 Filter Real

/-- Monotonicity interpolation from dyadic scales `2 ^ j` to all integers `N` for logarithmic
`k`-AP-free upper bounds with an implicit multiplicative constant. -/
def H1 : Prop :=
  ∀ (k : ℕ) (C ε : ℝ), 0 < C → 0 < ε →
    (∀ᶠ j : ℕ in atTop,
      (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)) →
    ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ C' * (N : ℝ) / Real.log (N : ℝ) ^ (1 + ε)

/-- Cofinal logarithmic saving along dyadic scales `N = 2 ^ j` with an implicit constant. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
    ∀ᶠ j : ℕ in atTop,
      (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, C, ε, hC, hε, hdy⟩ := h2 K
  obtain ⟨C', hC', hN⟩ := h1 k C ε hC hε hdy
  exact ⟨k, hK, C', ε, hC', hε, hN⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R2
