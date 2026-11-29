import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3

open Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R3_H2_R3.H1 := by
  intro C c A hC hc hA
  have hA1 : 0 < A - 1 := by linarith
  have hlog_top : Filter.Tendsto (fun p : ℕ => Real.log (p : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_top : Filter.Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have hpow_top : Filter.Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ)) ^ (A - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hA1).comp hll_top
  filter_upwards [hlog_top.eventually_ge_atTop 2,
    hll_top.eventually_ge_atTop (max 1 (Real.log C)),
    hpow_top.eventually_ge_atTop (4 / c)] with p hlog2 hll_ge hpow_ge
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hll_ge1 : 1 ≤ Real.log (Real.log (p : ℝ)) := le_trans (le_max_left _ _) hll_ge
  have hll_pos : 0 < Real.log (Real.log (p : ℝ)) := by linarith
  have hll_logC : Real.log C ≤ Real.log (Real.log (p : ℝ)) := le_trans (le_max_right _ _) hll_ge
  have hc_pow : 4 ≤ c * Real.log (Real.log (p : ℝ)) ^ (A - 1) := by
    rwa [div_le_iff₀ hc, mul_comm] at hpow_ge
  have hsplit : Real.log (Real.log (p : ℝ)) ^ A =
      Real.log (Real.log (p : ℝ)) ^ (A - 1) * Real.log (Real.log (p : ℝ)) := by
    conv_rhs => rhs; rw [← Real.rpow_one (Real.log (Real.log (p : ℝ)))]
    rw [← Real.rpow_add hll_pos]
    congr 1; ring
  have hexp_arg : Real.log C + 3 * Real.log (Real.log (p : ℝ)) ≤ c * Real.log (Real.log (p : ℝ)) ^ A := by
    rw [hsplit]
    have h4 : 4 * Real.log (Real.log (p : ℝ)) ≤
        c * (Real.log (Real.log (p : ℝ)) ^ (A - 1) * Real.log (Real.log (p : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hc_pow hll_pos.le
      linarith
    linarith
  have hexp_le : C * Real.log (p : ℝ) ^ (3 : ℝ) ≤ Real.exp (c * Real.log (Real.log (p : ℝ)) ^ A) := by
    have hlhs : C * Real.log (p : ℝ) ^ (3 : ℝ) = Real.exp (Real.log C + 3 * Real.log (Real.log (p : ℝ))) := by
      rw [Real.exp_add, Real.exp_log hC, Real.rpow_def_of_pos hlog_pos, mul_comm (Real.log (Real.log (p : ℝ))) 3]
    rw [hlhs]
    exact Real.exp_le_exp.mpr hexp_arg
  have hlog3_pos : 0 < Real.log (p : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos hlog_pos 3
  have hexp_pos : 0 < Real.exp (c * Real.log (Real.log (p : ℝ)) ^ A) := Real.exp_pos _
  have hneg : -c * Real.log (Real.log (p : ℝ)) ^ A = -(c * Real.log (Real.log (p : ℝ)) ^ A) := by ring
  rw [hneg, Real.exp_neg, one_div, ← div_eq_mul_inv, div_le_iff₀ hexp_pos, inv_mul_eq_div, le_div_iff₀ hlog3_pos]
  linarith
