import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3
import Mathlib

/-!
H1 normalizes the double cyclic box sum by the exact cardinality p^k,
expressing it as two finite averages. H2 retains the open local Gowers
inverse theorem with its box lower bound in normalized-average form.
Main applies H1 and clears the positive denominator p^k. The local
polynomial-phase inverse estimate remains an independent hypothesis.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2
open Filter Real
open scoped BigOperators Classical

def H1 : Prop :=
  ∀ (k p : ℕ) [Fact p.Prime], 1 ≤ k →
    ∀ F : ZMod p → (Fin (k - 1) → ZMod p) → ℝ,
      (𝔼 x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p, F x h) =
        (∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p, F x h) / (p : ℝ) ^ k

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ (p : ℕ) [Fact p.Prime], k ≤ p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x| ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        δ ^ 2 ^ (k - 1) ≤
          𝔼 x : ZMod p, 𝔼 h : Fin (k - 1) → ZMod p,
            ∏ w : Fin (k - 1) → Bool,
              f (x + ∑ j : Fin (k - 1), if w j then h j else 0) →
        ∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ (δ ^ C₁) / 2 ≤ (M : ℝ) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            δ ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal (f (a + (j : ZMod p) * d)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3.H1 := by
  intro normalize core k hk
  obtain ⟨C₁, C₂, hC₁, hC₂, hstep⟩ := core k hk
  refine ⟨C₁, C₂, hC₁, hC₂, ?_⟩
  intro p hp hkp f hf δ hδ hδ1 hbox
  apply hstep p hkp f hf δ hδ hδ1
  rw [normalize k p (by omega)]
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  apply (le_div_iff₀ (pow_pos hpR k)).mpr
  exact hbox

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R3_H1_R2
