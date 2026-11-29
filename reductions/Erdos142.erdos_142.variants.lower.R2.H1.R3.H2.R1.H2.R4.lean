import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1

/-!
# Dyadic geometric-grid reduction for quasipolynomial k-AP-free bounds (`Erdos142.R2.H1.R3.H2.R1.H2.R4`)

`OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1.H2` asks, for every `k ≥ 5`, for
constants `A > 1` and `c > 0` such that
`r k N ≤ N * exp (-c * (log (log N)) ^ A)` for all sufficiently large `N`.

By monotonicity of `r k` in `N`, interpolating each integer `N` by the next power of two
`2 ^ (Nat.log 2 N + 1) ≤ 2 * N` reduces this bound to the dyadic sequence `N = 2 ^ j` (`H2`),
losing at most a factor of `2` that is absorbed by halving `c`:
1. `H1`: Any eventual dyadic bound `r k (2 ^ j) ≤ 2 ^ j * exp (-c * (log j) ^ A)` (`A > 1, c > 0`)
   implies `r k N ≤ N * exp (-c' * (log (log N)) ^ A)` for some `c' > 0` and all large `N`.
2. `H2`: For every `k ≥ 5`, there exist `A > 1` and `c > 0` such that
   `r k (2 ^ j) ≤ 2 ^ j * exp (-c * (log j) ^ A)` eventually as `j → ∞`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4

open Erdos142 Filter Real

/-- Monotonicity interpolation from dyadic scales `2 ^ j` to all integers `N` for quasipolynomial
`k`-AP-free upper bounds. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A c : ℝ), 1 < A → 0 < c →
    (∀ᶠ j : ℕ in atTop,
      (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)) →
    ∃ c' : ℝ, 0 < c' ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c' * Real.log (Real.log (N : ℝ)) ^ A)

/-- Quasipolynomial `k`-AP-free extremal density bound along dyadic scales `N = 2 ^ j` for `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hdy⟩ := h2 k hk
  obtain ⟨c', hc', hN⟩ := h1 k A c hA hc hdy
  exact ⟨A, c', hA, hc', hN⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4
