import OMAStatements.S_oeis_a190724

/-!
Proof of the conjectured recurrence for OEIS A190724.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a190724

open PowerSeries

theorem sqS (R : PowerSeries ℚ) (hR : constantCoeff R = 1) :
    ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)) ^ 2 = R := by
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero (by
    change constantCoeff (R - 1) = 0
    simp [hR])
  rw [← subst_pow hs, pow_two, ← binomialSeries_add]
  norm_num
  rw [show (1 : ℚ) = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat, pow_one,
    ← coe_substAlgHom hs, map_add, map_one, coe_substAlgHom, subst_X hs]
  ring

theorem dnum (k : ℕ) [k.AtLeastTwo] :
    (PowerSeries.derivative ℚ) (no_index (OfNat.ofNat k : ℚ⟦X⟧)) = 0 := by
  rw [← Nat.cast_ofNat]; exact Derivation.map_natCast _ _

theorem ccnum (k : ℕ) [k.AtLeastTwo] :
    constantCoeff (no_index (OfNat.ofNat k : ℚ⟦X⟧)) = OfNat.ofNat k := map_ofNat _ k

theorem two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h; have := congrArg constantCoeff h; rw [ccnum] at this; simp at this

theorem le_aux (m c K : ℕ) (h : c ≤ K) : c ≤ m + K := by omega

theorem cX1 (F : ℚ⟦X⟧) (m : ℕ) :
    coeff m (X * (PowerSeries.derivative ℚ) F) = (m : ℚ) * coeff m F := by
  rcases m with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem cX2 (F : ℚ⟦X⟧) (m : ℕ) :
    coeff m (X * (X * (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) F))) =
      (m : ℚ) * ((m : ℚ) - 1) * coeff m F := by
  rcases m with _ | _ | m
  · simp
  · rw [coeff_succ_X_mul]; simp
  · rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    push_cast; ring

theorem main_proof : ∀ n : ℕ, 3 ≤ n →
    (2 * (n : ℚ) ^ 2 + 3 * (n : ℚ)) * a n + (-24 * (n : ℚ) ^ 2 - 30 * (n : ℚ) + 44) * a (n - 1)
      + (74 * (n : ℚ) ^ 2 + 73 * (n : ℚ) - 274) * a (n - 2)
      + (-12 * (n : ℚ) ^ 2 - 6 * (n : ℚ) + 60) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 - 24 * X + 74 * X ^ 2 - 12 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (1 - 6 * X + X ^ 2 + (1 - 7 * X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 6 * X + X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = 1 - 6 * X + X ^ 2 + (1 - 7 * X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-12 * X ^ 3 * A + 74 * X ^ 2 * A - 24 * X * A + 2 * A) = (X ^ 2 - 7 * X * S - 6 * X + S + 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (X ^ 2 - 6 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-12 * X ^ 3 * dA + 74 * X ^ 2 * dA - 24 * X * dA + 2 * dA) = (36 * X ^ 2 * A - 148 * X * A - 7 * X * dS + 2 * X + 24 * A - 7 * S + dS - 6) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (2 * X - 6) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (-12 * X ^ 3 * d2A + 74 * X ^ 2 * d2A - 24 * X * d2A + 2 * d2A) = (72 * X ^ 2 * dA + 72 * X * A - 296 * X * dA - 7 * X * d2S - 148 * A + 48 * dA - 14 * dS + d2S + 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 + 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((-12 * X ^ 5 * d2A - 90 * X ^ 4 * dA + 74 * X ^ 4 * d2A - 66 * X ^ 3 * A + 443 * X ^ 3 * dA - 24 * X ^ 3 * d2A + 168 * X ^ 2 * A - 102 * X ^ 2 * dA + 2 * X ^ 2 * d2A - 10 * X * A + 5 * X * dA) - (10 * X)) = 0 := by
    rw [hDdef]
    linear_combination (-13824 * X ^ 11 * S ^ 3 + 255744 * X ^ 10 * S ^ 3 - 1660032 * X ^ 9 * S ^ 3 + 4271680 * X ^ 8 * S ^ 3 - 3405312 * X ^ 7 * S ^ 3 + 1313472 * X ^ 6 * S ^ 3 - 282240 * X ^ 5 * S ^ 3 + 34752 * X ^ 4 * S ^ 3 - 2304 * X ^ 3 * S ^ 3 + 64 * X ^ 2 * S ^ 3) * hA2' + (-20736 * X ^ 10 * S ^ 3 + 425088 * X ^ 9 * S ^ 3 - 3022272 * X ^ 8 * S ^ 3 + 8408544 * X ^ 7 * S ^ 3 - 7044672 * X ^ 6 * S ^ 3 + 2836576 * X ^ 5 * S ^ 3 - 634176 * X ^ 4 * S ^ 3 + 81056 * X ^ 3 * S ^ 3 - 5568 * X ^ 2 * S ^ 3 + 160 * X * S ^ 3) * hA1' + (69120 * X ^ 9 * S ^ 3 - 1209600 * X ^ 8 * S ^ 3 + 7145856 * X ^ 7 * S ^ 3 - 16009664 * X ^ 6 * S ^ 3 + 10864192 * X ^ 5 * S ^ 3 - 3426432 * X ^ 4 * S ^ 3 + 564224 * X ^ 3 * S ^ 3 - 47296 * X ^ 2 * S ^ 3 + 1600 * X * S ^ 3) * hA0' + (48384 * X ^ 12 * S ^ 2 - 902016 * X ^ 11 * S ^ 2 + 5937984 * X ^ 10 * S ^ 2 - 15780896 * X ^ 9 * S ^ 2 + 14054432 * X ^ 8 * S ^ 2 - 6299808 * X ^ 7 * S ^ 2 + 1644576 * X ^ 6 * S ^ 2 - 262752 * X ^ 5 * S ^ 2 + 25440 * X ^ 4 * S ^ 2 - 1376 * X ^ 3 * S ^ 2 + 32 * X ^ 2 * S ^ 2) * hS2' + (-48384 * X ^ 13 - 48384 * X ^ 12 * S * dS + 1047168 * X ^ 12 + 169344 * X ^ 11 * S ^ 2 + 902016 * X ^ 11 * S * dS - 8644032 * X ^ 11 - 3288384 * X ^ 10 * S ^ 2 - 5937984 * X ^ 10 * S * dS + 33594848 * X ^ 10 + 22410720 * X ^ 9 * S ^ 2 + 15780896 * X ^ 9 * S * dS - 61397120 * X ^ 9 - 60842800 * X ^ 8 * S ^ 2 - 14054432 * X ^ 8 * S * dS + 48463104 * X ^ 8 + 52697808 * X ^ 7 * S ^ 2 + 6299808 * X ^ 7 * S * dS - 20544000 * X ^ 7 - 22644656 * X ^ 6 * S ^ 2 - 1644576 * X ^ 6 * S * dS + 5196480 * X ^ 6 + 5613584 * X ^ 5 * S ^ 2 + 262752 * X ^ 5 * S * dS - 813696 * X ^ 5 - 844048 * X ^ 4 * S ^ 2 - 25440 * X ^ 4 * S * dS + 77696 * X ^ 4 + 76144 * X ^ 3 * S ^ 2 + 1376 * X ^ 3 * S * dS - 4160 * X ^ 3 - 3792 * X ^ 2 * S ^ 2 - 32 * X ^ 2 * S * dS + 96 * X ^ 2 + 80 * X * S ^ 2) * hS1' + (96768 * X ^ 12 - 1804032 * X ^ 11 - 338688 * X ^ 10 * S ^ 2 + 12650112 * X ^ 10 + 5560704 * X ^ 9 * S ^ 2 - 41349184 * X ^ 9 - 30074688 * X ^ 8 * S ^ 2 + 63618112 * X ^ 8 + 60353696 * X ^ 7 * S ^ 2 - 42251072 * X ^ 7 - 42746304 * X ^ 6 * S ^ 2 + 14742080 * X ^ 6 + 14993184 * X ^ 5 * S ^ 2 - 2953408 * X ^ 5 - 2936768 * X ^ 4 * S ^ 2 + 343744 * X ^ 4 + 327904 * X ^ 3 * S ^ 2 - 21696 * X ^ 3 - 19520 * X ^ 2 * S ^ 2 + 576 * X ^ 2 + 480 * X * S ^ 2) * hS0'
  have hL : (C (5 : ℚ) * (X * dA) + C (2 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-10 : ℚ) * A + C (-102 : ℚ) * (X * dA) + C (-24 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (168 : ℚ) * A + C (443 : ℚ) * (X * dA) + C (74 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-66 : ℚ) * A + C (-90 : ℚ) * (X * dA) + C (-12 : ℚ) * (X * (X * d2A))) = C (10 : ℚ) * X ^ 1 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 3)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a190724

theorem OMA.solution : type_of% @OMA.S_oeis_a190724.main :=
  OMA.S_oeis_a190724.main_proof
