import OMAStatements.S_oeis_a186740
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a186740.main) := by
  rintro ⟨h1, -⟩
  have hnum : OMA.S_oeis_a186740.num 1 = 1 := by
    have hc0 : Nat.choose (2 * 1 - 0) 0 = 1 := by decide
    simp [OMA.S_oeis_a186740.num, hc0]
  have hden : OMA.S_oeis_a186740.den 1 = 1 - PowerSeries.X := by
    have hc0 : Nat.choose (2 * 1 - 0) 0 = 1 := by decide
    have hc1 : Nat.choose (2 * 1 - 1) 1 = 1 := by decide
    rw [OMA.S_oeis_a186740.den, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
    simp [sub_eq_add_neg]
  have hT0 : OMA.S_oeis_a186740.T 0 1 = 1 := by
    simp [OMA.S_oeis_a186740.T]
  have hT1 : OMA.S_oeis_a186740.T 1 1 = 2 := by
    have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
    have ha1 : ((1 : ℕ) : ℝ) * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1) = Real.pi / 3 := by
      norm_num
    have ha2 : ((2 : ℕ) : ℝ) * Real.pi / (2 * ((1 : ℕ) : ℝ) + 1) = Real.pi - Real.pi / 3 := by
      norm_num
      ring
    rw [OMA.S_oeis_a186740.T, hIcc, Finset.sum_pair (by decide), ha1, ha2,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have h := h1 1 le_rfl
  rw [hden, hnum] at h
  have hc := congrArg (PowerSeries.coeff (0 + 1)) h
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_one] at hc
  simp [hT0, hT1] at hc
  norm_num at hc
