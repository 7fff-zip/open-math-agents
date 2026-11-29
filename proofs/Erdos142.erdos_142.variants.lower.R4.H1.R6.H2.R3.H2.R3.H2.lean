import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3.H2 := by
  intro p x hp hx
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp1 : Real.exp 1 < (p : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hpR
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog1 : 1 < Real.log (p : ℝ) := (Real.lt_log_iff_exp_lt hp_pos).mpr hexp1
  have hx_le : x ≤ (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ) := by
    have h1 := (div_le_iff₀ hp_pos).mp hx
    linarith [show (1 / Real.log (p : ℝ) ^ (3 : ℝ)) * (p : ℝ) = (p : ℝ) / Real.log (p : ℝ) ^ (3 : ℝ) by ring]
  have hpow : Real.log (p : ℝ) ^ (1 + (1 : ℝ)) ≤ Real.log (p : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hlog1.le (by norm_num)
  have hden_pos : 0 < Real.log (p : ℝ) ^ (1 + (1 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  exact hx_le.trans (div_le_div_of_nonneg_left hp_pos.le hden_pos hpow)
