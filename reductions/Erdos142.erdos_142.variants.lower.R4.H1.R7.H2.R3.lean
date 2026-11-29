import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7

-- Reduction Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R3 of step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2
-- Credit: @Dolcruz

/-!
# Dyadic Geometric-Grid Reduction for Arbitrarily Long Progressions (`R4.H1.R7.H2.R3`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H2` from the continuous interval
scale `N` with denominator `(log N) ^ (1 + ε)` to the discrete dyadic scale `N = 2 ^ j` with
polynomial denominator `j ^ (1 + ε)`:

1. `H1` (Dyadic interpolation): for any `k : ℕ` and `ε > 0`, an eventual dyadic bound
   `r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε)` implies the eventual full-interval bound
   `r k N ≤ N / (log N) ^ (1 + ε / 2)` (using monotonicity of `r k`, the dyadic sandwich
   `N < 2 ^ (Nat.log 2 N + 1) ≤ 2 N`, and absorbing `2 * (log 2) ^ (1 + ε)` into `(log N) ^ (ε / 2)`).
2. `H2` (Dyadic-scale saving for arbitrarily long progressions): for every `K`, there exist
   `k ≥ K` and `ε > 0` such that `r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε)` eventually as `j → ∞`.

Conversely, any saving `r k N ≤ N / (log N) ^ (1 + ε)` restricts to `N = 2 ^ j` with
`log (2 ^ j) = j * log 2`, giving `r k (2 ^ j) ≤ 2 ^ j / j ^ (1 + ε / 2)` for large `j`, so
`H2` is logically equivalent to the parent step.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3

open Erdos142 Filter Real

/-- Eventual dyadic-scale polynomial saving in `j` implies eventual full-interval logarithmic saving
with exponent `1 + ε / 2`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    (∀ᶠ j : ℕ in atTop, (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)) →
    ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε / 2)

/-- Dyadic-scale power saving beyond one logarithm for arbitrarily long progressions. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j / (j : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7.H2 := by
  intro hinterp hdyadic K
  obtain ⟨k, hk, ε, hε, hbound⟩ := hdyadic K
  exact ⟨k, hk, ε / 2, by positivity, hinterp k ε hε hbound⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R3
