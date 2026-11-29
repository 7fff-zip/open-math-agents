import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1

-- Credit: @t1c1
-- An odd unitary perfect number would have 2-adic exponent zero.
-- The small-exponent classification leaves only 6, 60 and 90.
open OMA.R_Erdos1052_erdos_1052_R2 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1.H1 := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  refine ⟨hpos, ?_, (sum_udiv_eq_prod hpos.ne').symm.trans hsum⟩
  by_contra h
  have hz := Nat.factorization_eq_zero_of_not_dvd h
  rcases small_two_exponent hn (by omega) with rfl | rfl | rfl <;> norm_num at h
