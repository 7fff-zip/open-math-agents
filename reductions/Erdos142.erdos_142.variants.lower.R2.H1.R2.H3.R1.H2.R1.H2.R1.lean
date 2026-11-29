import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R1
import Mathlib

/-!
# Absorbing the implied constant with one extra logarithm

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H2.R1.H2` (for every `k ≥ 5`, eventually in primes `p`, every `k`-AP-free `E ⊆ ZMod p` has `|E| ≤ p / (log p) ^ 6`) to:

1. `H1` (absorbing the constant): for every real `C`, eventually `C * p / (log p) ^ 7 ≤ p / (log p) ^ 6`, since `log p → ∞`.
2. `H2`: for every `k ≥ 5` some real `C` with `|E| ≤ C * p / (log p) ^ 7` for every `k`-AP-free `E ⊆ ZMod p`, `p` a large prime.

`main` combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R1_H2_R1

open Erdos142 Filter

/-- A constant factor is absorbed by one extra power of `log p`. -/
def H1 : Prop :=
  ∀ C : ℝ, ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ 7 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 6

/-- The prime-field bound with one more logarithm and an arbitrary constant, for every `k ≥ 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 7

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R1.H2 := by
  intro h1 h2 k hk
  obtain ⟨C, hev⟩ := h2 k hk
  filter_upwards [hev, h1 C] with p hp hc hpr E hE
  exact (hp hpr E hE).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H2_R1_H2_R1
