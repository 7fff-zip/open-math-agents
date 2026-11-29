import OMAStatements.S_mo_464306

open PowerSeries Finset OMA.S_mo_464306

theorem OMA.solution : type_of% @OMA.S_mo_464306.main := by
  set B : PowerSeries (Polynomial ℚ) :=
    PowerSeries.mk fun j => Polynomial.C ((numDerangements j : ℚ) / (Nat.factorial j : ℚ)) with hB
  have h1 : S = rescale (Polynomial.X : Polynomial ℚ) (exp (Polynomial ℚ)) * B := by
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_mul, S, coeff_mk, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      coeff i (rescale (Polynomial.X : Polynomial ℚ) (exp (Polynomial ℚ))) * coeff j B)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [coeff_rescale, coeff_exp, hB, coeff_mk]
    have := (Nat.factorial_pos k).ne'
    have := (Nat.factorial_pos (n - k)).ne'
    rw [Polynomial.algebraMap_eq, mul_assoc, ← Polynomial.C_mul, mul_comm]
    congr 2
    field_simp
  have h2 : B * (1 - PowerSeries.X) = rescale (-1 : Polynomial ℚ) (exp (Polynomial ℚ)) := by
    refine PowerSeries.ext fun n => ?_
    rcases n with _ | n
    · simp [hB, numDerangements_zero]
    · rw [mul_sub, mul_one, map_sub, coeff_succ_mul_X, coeff_rescale, coeff_exp, hB, coeff_mk,
        coeff_mk]
      have hs := numDerangements_succ n
      have hq : (numDerangements (n + 1) : ℚ) = (n + 1) * numDerangements n - (-1) ^ n := by
        exact_mod_cast hs
      have hm : ((-1 : Polynomial ℚ)) ^ (n + 1) = Polynomial.C ((-1 : ℚ) ^ (n + 1)) := by simp
      rw [Polynomial.algebraMap_eq, ← Polynomial.C_sub, hm, ← Polynomial.C_mul]
      congr 1
      have := (Nat.factorial_pos n).ne'
      rw [Nat.factorial_succ, hq]
      push_cast
      field_simp
      ring
  rw [h1, mul_assoc, h2]
