import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2
import Mathlib

/-!
# Absorbing the implied constant with one extra logarithm

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R2.H2` (for every `k ≥ 5` some `C > 0` with `r k p ≤ C * p / (log p) ^ 5` for all large primes `p`) to:

1. `H1` (absorbing the constant): for every real `C`, eventually `C * p / (log p) ^ 6 ≤ p / (log p) ^ 5`, since `log p → ∞`.
2. `H2`: for every `k ≥ 5` some real `C` with `r k p ≤ C * p / (log p) ^ 6` for all large primes `p`.

`main` combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1

open Erdos142 Filter Real

/-- A constant factor is absorbed by one extra power of `log p`. -/
def H1 : Prop :=
  ∀ C : ℝ, ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ 6 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 5

/-- The bound with one more logarithm and an arbitrary constant, for every `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 6

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hev⟩ := h2 k hk
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hev, h1 C] with p hp hc hpr
  rw [one_mul]
  exact (hp hpr).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R2_H2_R1
