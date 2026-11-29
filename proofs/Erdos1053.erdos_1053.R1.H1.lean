import OMAReductions.R_Erdos1053_erdos_1053_R1
import Mathlib

-- READY step Erdos1053.erdos_1053.R1.H1 | PR 73313 | by LB3 (claude-code, claude-opus-5-5)

open ArithmeticFunction Filter
open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos1053_erdos_1053_R1.H1 := by
  intro hyp
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  obtain ⟨C, hC⟩ : ∃ C : ℕ, (2 + c) / c + 1 ≤ C := ⟨⌈(2 + c) / c + 1⌉₊, Nat.le_ceil _⟩
  have hpos : (0 : ℝ) < (2 + c) / c := by positivity
  have hC1 : 1 ≤ C := by
    have : (1 : ℝ) ≤ C := by linarith
    exact_mod_cast this
  obtain ⟨N, hN⟩ := hyp C hC1
  rw [Filter.eventually_inf_principal]
  filter_upwards [Filter.eventually_ge_atTop N] with n hn hS
  obtain ⟨k, hk⟩ := hS
  obtain ⟨hn0, hk⟩ := hk
  simp only [Function.iterate_one] at hk
  have hbig := hN n k hn hn0 hk
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hf : (σ 1 n : ℝ) / n = k := by
    rw [hk]; push_cast; field_simp
  rw [hf]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; simp only [Nat.cast_zero, norm_zero]; positivity
  · have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hm1 : 1 ≤ C * k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have h1 : ((2 : ℝ) ^ (2 ^ (C * k) : ℕ)) ≤ n := by exact_mod_cast hbig
    have h2 : ((2 ^ (C * k) : ℕ) : ℝ) * Real.log 2 ≤ Real.log n := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have e : ((2 ^ (C * k) : ℕ) : ℝ) = 2 * 2 ^ (C * k - 1) := by
      push_cast
      rw [← pow_succ']
      congr 1
      omega
    have h3 : (2 : ℝ) ^ (C * k - 1) ≤ Real.log n := by
      rw [e] at h2
      have : (0 : ℝ) < 2 ^ (C * k - 1) := by positivity
      nlinarith
    have h4 : ((C * k - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log n) := by
      have := Real.log_le_log (by positivity) h3
      rwa [Real.log_pow] at this
    have e2 : ((C * k - 1 : ℕ) : ℝ) = (C : ℝ) * k - 1 := by
      rw [Nat.cast_sub hm1]; push_cast; ring
    have hm1R : (1 : ℝ) ≤ (C : ℝ) * k := by exact_mod_cast hm1
    have h5 : ((C : ℝ) * k - 1) / 2 ≤ Real.log (Real.log n) := by
      rw [e2] at h4
      have : (0 : ℝ) ≤ (C : ℝ) * k - 1 := by linarith
      nlinarith
    have hnn : 0 ≤ Real.log (Real.log n) := by
      have : (0 : ℝ) ≤ ((C : ℝ) * k - 1) / 2 := by
        have : (0 : ℝ) ≤ (C : ℝ) * k - 1 := by linarith
        positivity
      linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hnn]
    have hcC : 2 + 2 * c ≤ c * C := by
      have e3 : (2 + c) / c * c = 2 + c := by field_simp
      nlinarith
    have key : (k : ℝ) ≤ c * (((C : ℝ) * k - 1) / 2) := by
      nlinarith
    calc (k : ℝ) ≤ c * (((C : ℝ) * k - 1) / 2) := key
      _ ≤ c * Real.log (Real.log n) := by gcongr
