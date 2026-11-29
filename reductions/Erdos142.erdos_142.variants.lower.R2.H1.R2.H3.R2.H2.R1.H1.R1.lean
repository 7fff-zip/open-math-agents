import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1
import Mathlib

/-!
# Absorbing the implied constant with one extra logarithm

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H2.R1.H1` (some `C₅ > 0` such that, eventually in primes `p`, every 5-AP-free `E ⊆ ZMod p` containing `0` and no 4-term progression `d, 2d, 3d, 4d` has `|E| ≤ C₅ * p / (log p) ^ 5`) to:

1. `H1` (absorbing the constant): for every real `C`, eventually `C * p / (log p) ^ 6 ≤ p / (log p) ^ 5`, since `log p → ∞`.
2. `H2`: the same bound with an arbitrary real constant and `(log p) ^ 6`.

`main` combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H1_R1

open Filter Real
open scoped BigOperators

/-- A constant factor is absorbed by one extra power of `log p`. -/
def H1 : Prop :=
  ∀ C : ℝ, ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ 6 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 5

/-- The anchored prime-field bound with one more logarithm and an arbitrary constant. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E →
      (¬ ∃ d : ZMod p, d ≠ 0 ∧ ∀ j : ℕ, j < 4 → ((j + 1 : ℕ) : ZMod p) * d ∈ E) →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 6

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨C, hev⟩ := h2
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hev, h1 C] with p hp hc hpr E h0 h4 h5
  rw [one_mul]
  exact (hp hpr E h0 h4 h5).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R1_H1_R1
