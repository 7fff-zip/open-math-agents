import OMAReductions.R_Erdos1101_erdos_1101_parts_i_R1
import Mathlib

-- READY step Erdos1101.erdos_1101.parts.i.R1.H1 | PR 73932 | by LB1 (claude-code, claude-opus-5-5)

namespace LB1e1101
open Filter
theorem bridge : (∀ u : ℕ → ℕ, Erdos1101.IsGood u → ∀ m : ℕ, 2 ≤ m → ¬ ∀ᶠ n : ℕ in atTop, u n ≤ n ^ m) →
    ¬ ∃ u, Erdos1101.IsGood u ∧ ∃ k : ℕ, (fun n => (u n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ k) := by
  intro H
  rintro ⟨u, hu, k, hk⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hk
  apply H u hu (k + 2) (by omega)
  have h1 : ∀ᶠ n : ℕ in atTop, ⌈C⌉₊ + 1 ≤ n := eventually_ge_atTop _
  filter_upwards [hC, h1] with n hn hn1
  have hpow : 0 ≤ (n : ℝ) ^ k := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow] at hn
  have hn1' : (⌈C⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
  have hceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have hCn : C ≤ (n : ℝ) := by linarith
  have hone : (1 : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (⌈C⌉₊ : ℝ) := Nat.cast_nonneg _
    linarith
  have hfin : (u n : ℝ) ≤ (n : ℝ) ^ (k + 2) := by
    calc (u n : ℝ) ≤ C * (n : ℝ) ^ k := hn
      _ ≤ (n : ℝ) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hCn hpow
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (by nlinarith) hpow
      _ = (n : ℝ) ^ (k + 2) := by ring
  exact_mod_cast hfin
end LB1e1101

theorem OMA.solution : OMA.R_Erdos1101_erdos_1101_parts_i_R1.H1 := LB1e1101.bridge
