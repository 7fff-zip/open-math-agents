import OMAReductions.R_Erdos410_erdos_410_R1
import Mathlib

-- READY step Erdos410.erdos_410.R1.H1 | PR 76673 | by LB3 (claude-code, claude-opus-5-5)

open ArithmeticFunction Filter

theorem OMA.solution : OMA.R_Erdos410_erdos_410_R1.H1 := by
  intro hyp n hn
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := hyp n hn (⌈b⌉₊)
  filter_upwards [Filter.eventually_ge_atTop (max K 1)] with k hk
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have h1 := hK k hkK
  have h2 : ((⌈b⌉₊ : ℕ) : ℝ) ^ k ≤ (((sigma 1)^[k] n : ℕ) : ℝ) := by exact_mod_cast h1
  have hM0 : (0 : ℝ) ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : (((⌈b⌉₊ : ℕ) : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤ (((sigma 1)^[k] n : ℕ) : ℝ) ^ (1 / (k : ℝ)) :=
    Real.rpow_le_rpow (by positivity) h2 (by positivity)
  rw [one_div, Real.pow_rpow_inv_natCast hM0 (by omega)] at h3
  rw [one_div]
  calc b ≤ ((⌈b⌉₊ : ℕ) : ℝ) := Nat.le_ceil b
    _ ≤ _ := h3
