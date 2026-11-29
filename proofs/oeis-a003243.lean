import OMAStatements.S_oeis_a003243

-- First disproof and statement: @ceejcake (#58809, #58738).
open OMA.S_oeis_a003243 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a003243.main) := by
  intro h
  have hv : a 12 - a 11 - a 10 - 2 * a 9 - 6 * a 8 + 14 * a 7 = -10 := by decide
  have hc := congrArg (coeff 11) h
  simp only [mul_sub, mul_add, mul_one, ← mul_assoc,
    ← map_ofNat (C : ℤ →+* PowerSeries ℤ), map_add, map_sub,
    coeff_mul_X_pow', coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_X_pow, coeff_C] at hc
  norm_num at hc
  omega
