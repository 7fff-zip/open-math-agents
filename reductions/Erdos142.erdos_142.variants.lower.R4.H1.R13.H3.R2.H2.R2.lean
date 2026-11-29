import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2
import Mathlib

/-!
# Prime-field saving beyond one logarithm, up to a constant factor

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R13.H3.R2.H2` (for every `k ≥ 3` some `δ > 0`
with `|E| ≤ p / (log p) ^ (1 + δ)` for every `k`-AP-free `E ⊆ ZMod p`, `p` a large prime) to:

1. `H1` (absorbing the constant): for every real `C` and `δ > 0`, eventually in `p`,
   `C * p / (log p) ^ (1 + 2 δ) ≤ p / (log p) ^ (1 + δ)`, because `(log p) ^ δ → ∞`.
2. `H2` (the saving with an implied constant): for every `k ≥ 3` there are `δ > 0` and `C` with
   `|E| ≤ C * p / (log p) ^ (1 + 2 δ)` for every `k`-AP-free `E ⊆ ZMod p`, `p` a large prime.
   This is the form in which density-increment arguments deliver the bound.

`main` takes `δ` from `H2` and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2

open Erdos142 Filter

/-- A constant factor is absorbed by an extra power `(log p) ^ δ`. -/
def H1 : Prop :=
  ∀ C δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

/-- Saving beyond one logarithm for `k`-AP-free subsets of `ZMod p`, with an implied constant. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2.H2 := by
  intro h1 h2 k hk
  obtain ⟨δ, C, hδ, hev⟩ := h2 k hk
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hev, h1 C δ hδ] with p hp hc hprime E hE
  exact (hp hprime E hE).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13_H3_R2_H2_R2
