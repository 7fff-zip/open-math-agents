import OMAStatements.S_oeis_a198956

open PowerSeries
open OMA.S_oeis_a198956 (P F a)

private theorem coeff_two_mul_rat (f g : PowerSeries ℚ) :
    coeff 2 (f * g) =
      constantCoeff f * coeff 2 g + coeff 1 f * coeff 1 g +
        coeff 2 f * constantCoeff g := by
  have h : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [coeff_mul, h]
  simp [Finset.sum_insert, coeff_zero_eq_constantCoeff_apply]
  ring

private theorem a_three : a 3 = 27 := by
  have h0 (k : ℕ) (hk : 0 < k) : constantCoeff (P 4 k) = 1 := by
    simp only [P, map_prod, map_sub, map_one, map_pow, constantCoeff_X]
    apply Finset.prod_eq_one
    intro m _
    simp [zero_pow (Nat.mul_ne_zero hk.ne' (Nat.succ_ne_zero m))]
  have h3 : coeff 1 (P 4 3 ^ 8) = 0 := by
    norm_num [P, Finset.prod_range_succ, coeff_one_pow, coeff_one_mul, coeff_X_pow]
  have h32 : coeff 2 (P 4 3 ^ 8) = 0 := by
    norm_num [P, Finset.prod_range_succ, pow_succ, coeff_two_mul_rat, coeff_one_mul,
      coeff_X_pow, coeff_X]
  have h9 : coeff 1 (P 4 9 ^ 3) = 0 := by
    norm_num [P, Finset.prod_range_succ, coeff_one_pow, coeff_one_mul, coeff_X_pow]
  have h1 : coeff 1 (P 4 1 ^ 3) = -3 := by
    norm_num [P, Finset.prod_range_succ, coeff_one_pow, coeff_one_mul, coeff_X_pow,
      coeff_one_X]
  have hc : constantCoeff (P 4 1 ^ 3) = 1 := by simp [h0]
  have hi : coeff 1 ((P 4 1 ^ 3)⁻¹) = 3 := by
    have h := congrArg (coeff (R := ℚ) 1) (PowerSeries.mul_inv_cancel (P 4 1 ^ 3) (by simp [hc]))
    rw [coeff_one_mul, constantCoeff_inv, hc, h1] at h
    simp at h
    linarith
  change coeff 3 (F 4) = 27
  unfold F
  have hx (f : PowerSeries ℚ) : coeff 3 (X * f) = coeff 2 f := by
    simpa only [pow_one] using coeff_X_pow_mul f 1 2
  have hy (f : PowerSeries ℚ) : coeff 2 (X * f) = coeff 1 f := by
    simpa only [pow_one] using coeff_X_pow_mul f 1 1
  have he : X * P 4 3 ^ 8 * (1 + 9 * X * P 4 9 ^ 3 * (P 4 1 ^ 3)⁻¹) =
      X * (P 4 3 ^ 8 + X * (9 * (P 4 3 ^ 8 * (P 4 9 ^ 3 * (P 4 1 ^ 3)⁻¹)))) := by
    ring
  rw [he, hx, map_add, h32, hy, coeff_one_mul, coeff_one_mul, coeff_one_mul]
  have hn : C (9 : ℚ) = 9 := map_ofNat C 9
  rw [← hn]
  norm_num [h0, h3, h9, hi, hc, constantCoeff_inv, coeff_C]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a198956.main) := by
  intro h
  have h' := h.2.2.1 1 (by decide)
  change a 3 = 3 at h'
  rw [a_three] at h'
  norm_num at h'
