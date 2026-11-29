import OMAStatements.S_oeis_a190725

/-!
Proof of the conjectured recurrence for OEIS A190725.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a190725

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

theorem main_proof : ∀ n : ℕ, 4 ≤ n →
    (2 * (n : ℚ) ^ 2 - 3 * (n : ℚ)) * a n + (-6 * (n : ℚ) ^ 2 + 15 * (n : ℚ) - 8) * a (n - 1)
      + (-32 * (n : ℚ) ^ 2 + 64 * (n : ℚ) - 22) * a (n - 2)
      + (-6 * (n : ℚ) ^ 2 + 9 * (n : ℚ) - 2) * a (n - 3)
      + (2 * (n : ℚ) ^ 2 - 5 * (n : ℚ) + 2) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 - 6 * X - 32 * X ^ 2 - 6 * X ^ 3 + 2 * X ^ 4 with hDdef
  set A : ℚ⟦X⟧ := (-1 + 6 * X - X ^ 2 + (3 + 3 * X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 6 * X + X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -1 + 6 * X - X ^ 2 + (3 + 3 * X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (2 * X ^ 4 * A - 6 * X ^ 3 * A - 32 * X ^ 2 * A - 6 * X * A + 2 * A) = (-X ^ 2 + 3 * X * S + 6 * X + 3 * S - 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (X ^ 2 - 6 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (2 * X ^ 4 * dA - 6 * X ^ 3 * dA - 32 * X ^ 2 * dA - 6 * X * dA + 2 * dA) = (-8 * X ^ 3 * A + 18 * X ^ 2 * A + 64 * X * A + 3 * X * dS - 2 * X + 6 * A + 3 * S + 3 * dS + 6) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (2 * X - 6) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (2 * X ^ 4 * d2A - 6 * X ^ 3 * d2A - 32 * X ^ 2 * d2A - 6 * X * d2A + 2 * d2A) = (-16 * X ^ 3 * dA - 24 * X ^ 2 * A + 36 * X ^ 2 * dA + 36 * X * A + 128 * X * dA + 3 * X * d2S + 64 * A + 12 * dA + 6 * dS + 3 * d2S - 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 + 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((2 * X ^ 6 * d2A + 13 * X ^ 5 * dA - 6 * X ^ 5 * d2A + 14 * X ^ 4 * A - 33 * X ^ 4 * dA - 32 * X ^ 4 * d2A - 29 * X ^ 3 * A - 96 * X ^ 3 * dA - 6 * X ^ 3 * d2A - 22 * X ^ 2 * A - 3 * X ^ 2 * dA + 2 * X ^ 2 * d2A + X * A - X * dA) - (-2 * X)) = 0 := by
    rw [hDdef]
    linear_combination (64 * X ^ 14 * S ^ 3 - 576 * X ^ 13 * S ^ 3 - 1344 * X ^ 12 * S ^ 3 + 16128 * X ^ 11 * S ^ 3 + 25152 * X ^ 10 * S ^ 3 - 135360 * X ^ 9 * S ^ 3 - 320128 * X ^ 8 * S ^ 3 - 135360 * X ^ 7 * S ^ 3 + 25152 * X ^ 6 * S ^ 3 + 16128 * X ^ 5 * S ^ 3 - 1344 * X ^ 4 * S ^ 3 - 576 * X ^ 3 * S ^ 3 + 64 * X ^ 2 * S ^ 3) * hA2' + (-96 * X ^ 13 * S ^ 3 + 672 * X ^ 12 * S ^ 3 + 2656 * X ^ 11 * S ^ 3 - 16704 * X ^ 10 * S ^ 3 - 43168 * X ^ 9 * S ^ 3 + 103584 * X ^ 8 * S ^ 3 + 320128 * X ^ 7 * S ^ 3 + 167136 * X ^ 6 * S ^ 3 - 7136 * X ^ 5 * S ^ 3 - 15552 * X ^ 4 * S ^ 3 + 32 * X ^ 3 * S ^ 3 + 480 * X ^ 2 * S ^ 3 - 32 * X * S ^ 3) * hA1' + (64 * X ^ 12 * S ^ 3 - 256 * X ^ 11 * S ^ 3 - 1344 * X ^ 10 * S ^ 3 + 6592 * X ^ 9 * S ^ 3 + 8960 * X ^ 8 * S ^ 3 - 97984 * X ^ 7 * S ^ 3 - 246080 * X ^ 6 * S ^ 3 - 161536 * X ^ 5 * S ^ 3 - 27072 * X ^ 4 * S ^ 3 + 5440 * X ^ 3 * S ^ 3 + 1280 * X ^ 2 * S ^ 3 - 64 * X * S ^ 3) * hA0' + (96 * X ^ 15 * S ^ 2 - 768 * X ^ 14 * S ^ 2 - 2880 * X ^ 13 * S ^ 2 + 22176 * X ^ 12 * S ^ 2 + 61920 * X ^ 11 * S ^ 2 - 165312 * X ^ 10 * S ^ 2 - 683232 * X ^ 9 * S ^ 2 - 683232 * X ^ 8 * S ^ 2 - 165312 * X ^ 7 * S ^ 2 + 61920 * X ^ 6 * S ^ 2 + 22176 * X ^ 5 * S ^ 2 - 2880 * X ^ 4 * S ^ 2 - 768 * X ^ 3 * S ^ 2 + 96 * X ^ 2 * S ^ 2) * hS2' + (-96 * X ^ 16 - 96 * X ^ 15 * S * dS + 1056 * X ^ 15 + 48 * X ^ 14 * S ^ 2 + 768 * X ^ 14 * S * dS + 576 * X ^ 14 - 864 * X ^ 13 * S ^ 2 + 2880 * X ^ 13 * S * dS - 30816 * X ^ 13 + 960 * X ^ 12 * S ^ 2 - 22176 * X ^ 12 * S * dS + 4608 * X ^ 12 + 27312 * X ^ 11 * S ^ 2 - 61920 * X ^ 11 * S * dS + 351072 * X ^ 11 - 14352 * X ^ 10 * S ^ 2 + 165312 * X ^ 10 * S * dS + 187296 * X ^ 10 - 315456 * X ^ 9 * S ^ 2 + 683232 * X ^ 9 * S * dS - 1366464 * X ^ 9 - 324816 * X ^ 8 * S ^ 2 + 683232 * X ^ 8 * S * dS - 1884384 * X ^ 8 + 324816 * X ^ 7 * S ^ 2 + 165312 * X ^ 7 * S * dS - 557856 * X ^ 7 + 315456 * X ^ 6 * S ^ 2 - 61920 * X ^ 6 * S * dS + 163584 * X ^ 6 + 14352 * X ^ 5 * S ^ 2 - 22176 * X ^ 5 * S * dS + 69408 * X ^ 5 - 27312 * X ^ 4 * S ^ 2 + 2880 * X ^ 4 * S * dS - 7872 * X ^ 4 - 960 * X ^ 3 * S ^ 2 + 768 * X ^ 3 * S * dS - 2400 * X ^ 3 + 864 * X ^ 2 * S ^ 2 - 96 * X ^ 2 * S * dS + 288 * X ^ 2 - 48 * X * S ^ 2) * hS1' + (192 * X ^ 15 - 1536 * X ^ 14 - 96 * X ^ 13 * S ^ 2 - 4224 * X ^ 13 + 1440 * X ^ 12 * S ^ 2 + 41280 * X ^ 12 + 3168 * X ^ 11 * S ^ 2 + 57792 * X ^ 11 - 34368 * X ^ 10 * S ^ 2 - 369024 * X ^ 10 - 82848 * X ^ 9 * S ^ 2 - 540096 * X ^ 9 + 43680 * X ^ 8 * S ^ 2 + 985152 * X ^ 8 - 71808 * X ^ 7 * S ^ 2 + 2020992 * X ^ 7 - 721440 * X ^ 6 * S ^ 2 + 950208 * X ^ 6 - 587232 * X ^ 5 * S ^ 2 + 5952 * X ^ 5 - 111552 * X ^ 4 * S ^ 2 - 71808 * X ^ 4 + 20256 * X ^ 3 * S ^ 2 - 4608 * X ^ 3 + 5088 * X ^ 2 * S ^ 2 + 1728 * X ^ 2 - 288 * X * S ^ 2) * hS0'
  have hL : (C (-1 : ℚ) * (X * dA) + C (2 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (1 : ℚ) * A + C (-3 : ℚ) * (X * dA) + C (-6 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-22 : ℚ) * A + C (-96 : ℚ) * (X * dA) + C (-32 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-29 : ℚ) * A + C (-33 : ℚ) * (X * dA) + C (-6 : ℚ) * (X * (X * d2A))) + X ^ 4 * (C (14 : ℚ) * A + C (13 : ℚ) * (X * dA) + C (2 : ℚ) * (X * (X * d2A))) = C (-2 : ℚ) * X ^ 1 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 4)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a190725

theorem OMA.solution : type_of% @OMA.S_oeis_a190725.main :=
  OMA.S_oeis_a190725.main_proof
