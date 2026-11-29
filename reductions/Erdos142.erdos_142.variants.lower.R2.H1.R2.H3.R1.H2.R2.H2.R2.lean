import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2
import Mathlib

/-!
# Absorbing the implied constant with one extra logarithm

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R2.H2` (for every `k ≥ 5`, eventually `32 * r k N * (log N) ^ 4 ≤ N`) to:

1. `H1` (absorbing the constant): for every real `C`, eventually `32 * (C * N / (log N) ^ 5) * (log N) ^ 4 ≤ N`, since `log N → ∞`.
2. `H2`: for every `k ≥ 5` some real `C` with `r k N ≤ C * N / (log N) ^ 5` for all large `N`.

`main` combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2

open Erdos142 Filter Real

/-- A constant factor is absorbed by one extra power of `log N`. -/
def H1 : Prop :=
  ∀ C : ℝ, ∀ᶠ N : ℕ in atTop,
    32 * (C * (N : ℝ) / Real.log (N : ℝ) ^ 5) * Real.log (N : ℝ) ^ 4 ≤ (N : ℝ)

/-- The bound `r k N ≤ C * N / (log N) ^ 5` with an arbitrary constant, for every `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ C * (N : ℝ) / Real.log (N : ℝ) ^ 5

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hev⟩ := h2 k hk
  filter_upwards [hev, h1 C] with N hN hc
  refine le_trans ?_ hc
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) (by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R2_H2_R2
