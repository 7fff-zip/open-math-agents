import OMAReductions.R_Erdos142_erdos_142_variants_lower_R6_H2_R1

open Real Filter in

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R6_H2_R1.H2 := by
  intro c η hc hη
  have E := eventually_gt_atTop (0:ℝ)
  have l : 0 < log 4 := by positivity
  apply ((summable_nat_rpow.2 (neg_lt_neg one_lt_two)).mul_right _).of_norm_bounded_eventually_nat
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const l).eventually (E.and (tendsto_log_atTop.eventually (E.and (((tendsto_rpow_atTop hη).const_mul_atTop hc).eventually_ge_atTop 2))))] with j ⟨hz,hy,hj⟩
  rw [log_pow, norm_eq_abs, abs_exp, ← mul_rpow j.cast_nonneg l.le, rpow_def_of_pos hz, exp_le_exp, rpow_add hy, rpow_one]
  nlinarith
