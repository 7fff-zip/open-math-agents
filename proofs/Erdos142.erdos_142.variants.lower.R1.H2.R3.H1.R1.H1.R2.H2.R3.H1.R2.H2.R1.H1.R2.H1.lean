import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2
import Mathlib.Analysis.Complex.ExponentialBounds

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H1_R2.H1 := by
  intro N s C B hC hB hs hsN h
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ N := by exact_mod_cast hsN
  have hN' : (0 : ℝ) < N := lt_of_lt_of_le hs' hsN'
  set L := Real.log ((N : ℝ) / (s : ℝ)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_div hs').2 hsN')
  have h2L : (2 : ℝ) ≤ (2 + L) ^ B := by
    have h1 : (1 : ℝ) ≤ 2 + L := by linarith
    calc (2 : ℝ) ≤ 2 + L := by linarith
      _ ≤ (2 + L) ^ B := le_self_pow₀ h1 (Nat.pos_iff_ne_zero.mp hB)
  have h4 : (4 : ℝ) ≤ C * (2 + L) ^ B := by nlinarith
  have hlogN : (4 : ℝ) ≤ Real.log N := le_trans h4 h
  have hexp4 : (48 : ℝ) < Real.exp 4 := by
    have he := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h0 : (0 : ℝ) ≤ 2.7182818283 := by norm_num
    calc (48 : ℝ) < (2.7182818283 : ℝ) ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ h0 he.le 4
  have hN48r : (48 : ℝ) < N := by
    calc (48 : ℝ) < Real.exp 4 := hexp4
      _ ≤ Real.exp (Real.log N) := Real.exp_le_exp.mpr hlogN
      _ = N := Real.exp_log hN'
  have hN48 : 48 ≤ N := by
    have : (48 : ℝ) ≤ N := hN48r.le
    exact_mod_cast this
  refine ⟨hN48, ?_⟩
  have hm : N ≤ 4 * (N / 3) := by omega
  have hmpos : 0 < N / 3 := by omega
  have hm' : (N : ℝ) ≤ 4 * ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hm
  have hmpos' : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hmpos
  have hlog4 : Real.log 4 ≤ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have hlogle : Real.log N ≤ Real.log 4 + Real.log ((N / 3 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) hmpos'.ne']
    exact Real.log_le_log hN' hm'
  linarith
