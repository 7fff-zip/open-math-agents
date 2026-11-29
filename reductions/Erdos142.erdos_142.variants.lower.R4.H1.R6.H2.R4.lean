import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6

-- Reduction Erdos142.erdos_142.variants.lower.R4.H1.R6.H2.R4 of step Erdos142.erdos_142.variants.lower.R4.H1.R6.H2
-- Credit: @Dolcruz

/-!
# Weighted Dyadic Density Summability Reduction for Progressions of Length ≥ 4 (`R4.H1.R6.H2.R4`)

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6.H2` (power saving beyond one logarithm
for every progression length `k ≥ 4`) to weighted summability of the dyadic densities
`r k (2 ^ j) / 2 ^ j`:

1. `H1` (Weighted Olivier condensation + dyadic interpolation): for any `k : ℕ` and `ε > 0`,
   summability of `j ^ ε * (r k (2 ^ j) / 2 ^ j)` implies the eventual full-interval bound
   `r k N ≤ N / (log N) ^ (1 + ε / 2)` (via subadditivity of `r k`, antitonicity of the dyadic
   density, tail comparison on `[j / 2, j]`, and dyadic grid interpolation).
2. `H2` (Weighted dyadic density summability for `k ≥ 4`): for every `k ≥ 4`, there exists
   `ε > 0` such that `∑_j j ^ ε * (r k (2 ^ j) / 2 ^ j) < ∞`.

Conversely, any saving `r k N ≤ N / (log N) ^ (1 + ε)` gives `r k (2 ^ j) / 2 ^ j = O(j ^ (-(1 + ε)))`,
so `j ^ (ε / 2) * (r k (2 ^ j) / 2 ^ j)` is summable; thus `H2` is logically equivalent to the
parent step while turning the pointwise asymptotic bound into a global `ℓ¹` summability criterion.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4

open Erdos142 Filter Real

/-- Weighted summability of dyadic `k`-AP-free densities implies the eventual logarithmic power
saving on all intervals `[1, N]`. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ ε : ℝ, 0 < ε →
    Summable (fun j : ℕ => (j : ℝ) ^ ε * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j)) →
    ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε / 2)

/-- Weighted dyadic density summability for all progression lengths `k ≥ 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ ε : ℝ, 0 < ε ∧
    Summable (fun j : ℕ => (j : ℝ) ^ ε * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6.H2 := by
  intro holiv hsum k hk
  obtain ⟨ε, hε, hs⟩ := hsum k hk
  exact ⟨ε / 2, by positivity, holiv k ε hε hs⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R4
