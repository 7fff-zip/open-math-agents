import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1
import Mathlib

/-!
# Integer density bound at large primes for long progressions, up to a constant factor

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R1.H2` (for every `K` some `k ≥ K`,
`k ≥ 2`, and `ε > 0` with `r k p ≤ p / (log p) ^ (1 + ε)` for all large primes `p`) to:

1. `H1` (absorbing the constant): for every real `C` and `δ > 0`, eventually in `p`,
   `C * p / (log p) ^ (1 + 2 δ) ≤ p / (log p) ^ (1 + δ)`, because `(log p) ^ δ → ∞`.
2. `H2` (the bound with an implied constant): for every `K` there are `k ≥ K`, `k ≥ 2`, `δ > 0`
   and `C` with `r k p ≤ C * p / (log p) ^ (1 + 2 δ)` for all large primes `p`.

`main` takes `ε = δ` from `H2` and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1_H2_R1

open Erdos142 Filter

/-- A constant factor is absorbed by an extra power `(log p) ^ δ`. -/
def H1 : Prop :=
  ∀ C δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

/-- The integer density bound at large primes for long progressions, with an implied constant. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 2 ≤ k ∧ ∃ δ C : ℝ, 0 < δ ∧
    ∀ᶠ p : ℕ in atTop, p.Prime →
    (r k p : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, hk2, δ, C, hδ, hev⟩ := h2 K
  refine ⟨k, hK, hk2, δ, hδ, ?_⟩
  filter_upwards [hev, h1 C δ hδ] with p hp hc hprime
  exact (hp hprime).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R1_H2_R1
