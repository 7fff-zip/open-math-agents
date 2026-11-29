import OMAStatements.S_oeis_a191526

/-!
Proof of the conjectured recurrence for OEIS A191526.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a191526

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
    (-6 * (n : ℚ) ^ 2 + 14 * (n : ℚ) + 20) * a n + (12 * (n : ℚ) - 60) * a (n - 1)
      + (21 * (n : ℚ) ^ 2 - 97 * (n : ℚ) + 122) * a (n - 2) + (6 * (n : ℚ) - 30) * a (n - 3)
      + (12 * (n : ℚ) ^ 2 - 52 * (n : ℚ) + 56) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 4 - 8 * X + 2 * X ^ 2 - 4 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (-1 + 3 * X - 2 * X ^ 2 + (1 + X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 4 * X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -1 + 3 * X - 2 * X ^ 2 + (1 + X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-4 * X ^ 3 * A + 2 * X ^ 2 * A - 8 * X * A + 4 * A) = (-2 * X ^ 2 + X * S + 3 * X + S - 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-4 * X ^ 2 + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-4 * X ^ 3 * dA + 2 * X ^ 2 * dA - 8 * X * dA + 4 * dA) = (12 * X ^ 2 * A - 4 * X * A + X * dS - 4 * X + 8 * A + S + dS + 3) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-8 * X) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (-4 * X ^ 3 * d2A + 2 * X ^ 2 * d2A - 8 * X * d2A + 4 * d2A) = (24 * X ^ 2 * dA + 24 * X * A - 8 * X * dA + X * d2S - 4 * A + 16 * dA + 2 * dS + d2S - 4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 - 8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((12 * X ^ 6 * d2A + 32 * X ^ 5 * dA + 8 * X ^ 4 * A + 6 * X ^ 4 * dA + 21 * X ^ 4 * d2A - 18 * X ^ 3 * A - 34 * X ^ 3 * dA + 46 * X ^ 2 * A + 12 * X ^ 2 * dA - 6 * X ^ 2 * d2A - 60 * X * A + 20 * X * dA) - (-20 * X ^ 2 + 20 * X)) = 0 := by
    rw [hDdef]
    linear_combination (1536 * X ^ 12 * S ^ 3 - 1536 * X ^ 11 * S ^ 3 + 9216 * X ^ 10 * S ^ 3 - 8832 * X ^ 9 * S ^ 3 + 18336 * X ^ 8 * S ^ 3 - 16128 * X ^ 7 * S ^ 3 + 11712 * X ^ 6 * S ^ 3 - 7680 * X ^ 5 * S ^ 3 - 1152 * X ^ 4 * S ^ 3 + 3072 * X ^ 3 * S ^ 3 - 768 * X ^ 2 * S ^ 3) * hA2' + (-5120 * X ^ 11 * S ^ 3 + 4352 * X ^ 10 * S ^ 3 - 29952 * X ^ 9 * S ^ 3 + 24640 * X ^ 8 * S ^ 3 - 56512 * X ^ 7 * S ^ 3 + 43392 * X ^ 6 * S ^ 3 - 29824 * X ^ 5 * S ^ 3 + 17152 * X ^ 4 * S ^ 3 + 9984 * X ^ 3 * S ^ 3 - 11776 * X ^ 2 * S ^ 3 + 2560 * X * S ^ 3) * hA1' + (7168 * X ^ 10 * S ^ 3 - 7680 * X ^ 9 * S ^ 3 + 45696 * X ^ 8 * S ^ 3 - 46400 * X ^ 7 * S ^ 3 + 102144 * X ^ 6 * S ^ 3 - 94080 * X ^ 5 * S ^ 3 + 89600 * X ^ 4 * S ^ 3 - 65280 * X ^ 3 * S ^ 3 + 21504 * X ^ 2 * S ^ 3 - 2560 * X * S ^ 3) * hA0' + (768 * X ^ 13 * S ^ 2 + 3840 * X ^ 11 * S ^ 2 + 192 * X ^ 10 * S ^ 2 + 4752 * X ^ 9 * S ^ 2 + 1104 * X ^ 8 * S ^ 2 - 2208 * X ^ 7 * S ^ 2 + 2016 * X ^ 6 * S ^ 2 - 4416 * X ^ 5 * S ^ 2 + 960 * X ^ 4 * S ^ 2 + 1152 * X ^ 3 * S ^ 2 - 384 * X ^ 2 * S ^ 2) * hS2' + (3072 * X ^ 14 - 768 * X ^ 13 * S * dS - 1024 * X ^ 12 * S ^ 2 + 15360 * X ^ 12 - 1920 * X ^ 11 * S ^ 2 - 3840 * X ^ 11 * S * dS + 768 * X ^ 11 - 3584 * X ^ 10 * S ^ 2 - 192 * X ^ 10 * S * dS + 19008 * X ^ 10 - 11488 * X ^ 9 * S ^ 2 - 4752 * X ^ 9 * S * dS + 4416 * X ^ 9 + 2400 * X ^ 8 * S ^ 2 - 1104 * X ^ 8 * S * dS - 8832 * X ^ 8 - 22688 * X ^ 7 * S ^ 2 + 2208 * X ^ 7 * S * dS + 8064 * X ^ 7 + 18496 * X ^ 6 * S ^ 2 - 2016 * X ^ 6 * S * dS - 17664 * X ^ 6 - 14016 * X ^ 5 * S ^ 2 + 4416 * X ^ 5 * S * dS + 3840 * X ^ 5 + 12416 * X ^ 4 * S ^ 2 - 960 * X ^ 4 * S * dS + 4608 * X ^ 4 + 2176 * X ^ 3 * S ^ 2 - 1152 * X ^ 3 * S * dS - 1536 * X ^ 3 - 5376 * X ^ 2 * S ^ 2 + 384 * X ^ 2 * S * dS + 1280 * X * S ^ 2) * hS1' + (-6144 * X ^ 13 + 2048 * X ^ 11 * S ^ 2 - 32256 * X ^ 11 + 3840 * X ^ 10 * S ^ 2 - 1536 * X ^ 10 + 8064 * X ^ 9 * S ^ 2 - 46080 * X ^ 9 + 23936 * X ^ 8 * S ^ 2 - 9216 * X ^ 8 - 768 * X ^ 7 * S ^ 2 + 6144 * X ^ 7 + 51456 * X ^ 6 * S ^ 2 - 18432 * X ^ 6 - 34304 * X ^ 5 * S ^ 2 + 36864 * X ^ 5 + 41472 * X ^ 4 * S ^ 2 - 12288 * X ^ 4 - 33792 * X ^ 3 * S ^ 2 + 7168 * X ^ 2 * S ^ 2) * hS0'
  have hL : (C (20 : ℚ) * (X * dA) + C (-6 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-60 : ℚ) * A + C (12 : ℚ) * (X * dA)) + X ^ 2 * (C (46 : ℚ) * A + C (-34 : ℚ) * (X * dA) + C (21 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-18 : ℚ) * A + C (6 : ℚ) * (X * dA)) + X ^ 4 * (C (8 : ℚ) * A + C (32 : ℚ) * (X * dA) + C (12 : ℚ) * (X * (X * d2A))) = C (20 : ℚ) * X ^ 1 + C (-20 : ℚ) * X ^ 2 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 5)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a191526

theorem OMA.solution : type_of% @OMA.S_oeis_a191526.main :=
  OMA.S_oeis_a191526.main_proof
