import OMAStatements.S_oeis_a116881

/-!
Proof of the conjectured recurrence for OEIS A116881.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a116881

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

theorem main_proof : ∀ n : ℕ, 2 ≤ n →
    (3 * (n : ℚ) ^ 2 - 4 * (n : ℚ)) * a n + (-21 * (n : ℚ) ^ 2 + 43 * (n : ℚ) - 10) * a (n - 1)
      + (-24 * (n : ℚ) ^ 2 + 20 * (n : ℚ) - 4) * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 - 12 * X - 30 * X ^ 2 - 16 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (1 - 10 * X + 16 * X ^ 2 + (1 + 10 * X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 8 * X := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = 1 - 10 * X + 16 * X ^ 2 + (1 + 10 * X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-16 * X ^ 3 * A - 30 * X ^ 2 * A - 12 * X * A + 2 * A) = (16 * X ^ 2 + 10 * X * S - 10 * X + S + 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-8 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-16 * X ^ 3 * dA - 30 * X ^ 2 * dA - 12 * X * dA + 2 * dA) = (48 * X ^ 2 * A + 60 * X * A + 10 * X * dS + 32 * X + 12 * A + 10 * S + dS - 10) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (-16 * X ^ 3 * d2A - 30 * X ^ 2 * d2A - 12 * X * d2A + 2 * d2A) = (96 * X ^ 2 * dA + 96 * X * A + 120 * X * dA + 10 * X * d2S + 60 * A + 24 * dA + 20 * dS + d2S + 32) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((-24 * X ^ 4 * d2A - 100 * X ^ 3 * dA - 21 * X ^ 3 * d2A - 60 * X ^ 2 * A - 20 * X ^ 2 * dA + 3 * X ^ 2 * d2A + 12 * X * A - X * dA) - (8 * X)) = 0 := by
    rw [hDdef]
    linear_combination (-49152 * X ^ 10 * S ^ 3 - 227328 * X ^ 9 * S ^ 3 - 401664 * X ^ 8 * S ^ 3 - 318624 * X ^ 7 * S ^ 3 - 84000 * X ^ 6 * S ^ 3 + 20928 * X ^ 5 * S ^ 3 + 7872 * X ^ 4 * S ^ 3 - 1824 * X ^ 3 * S ^ 3 + 96 * X ^ 2 * S ^ 3) * hA2' + (90112 * X ^ 9 * S ^ 3 + 370688 * X ^ 8 * S ^ 3 + 572800 * X ^ 7 * S ^ 3 + 387584 * X ^ 6 * S ^ 3 + 82144 * X ^ 5 * S ^ 3 - 19072 * X ^ 4 * S ^ 3 - 4928 * X ^ 3 * S ^ 3 + 896 * X ^ 2 * S ^ 3 - 32 * X * S ^ 3) * hA1' + (-98304 * X ^ 8 * S ^ 3 - 384000 * X ^ 7 * S ^ 3 - 554112 * X ^ 6 * S ^ 3 - 342336 * X ^ 5 * S ^ 3 - 67584 * X ^ 4 * S ^ 3 + 5760 * X ^ 3 * S ^ 3 - 384 * X ^ 2 * S ^ 3 + 192 * X * S ^ 3) * hA0' + (-245760 * X ^ 11 * S ^ 2 - 1161216 * X ^ 10 * S ^ 2 - 2121984 * X ^ 9 * S ^ 2 - 1793952 * X ^ 8 * S ^ 2 - 579312 * X ^ 7 * S ^ 2 + 62640 * X ^ 6 * S ^ 2 + 49824 * X ^ 5 * S ^ 2 - 5184 * X ^ 4 * S ^ 2 - 432 * X ^ 3 * S ^ 2 + 48 * X ^ 2 * S ^ 2) * hS2' + (245760 * X ^ 11 * S * dS - 983040 * X ^ 11 - 40960 * X ^ 10 * S ^ 2 + 1161216 * X ^ 10 * S * dS - 4644864 * X ^ 10 - 374784 * X ^ 9 * S ^ 2 + 2121984 * X ^ 9 * S * dS - 8487936 * X ^ 9 - 967296 * X ^ 8 * S ^ 2 + 1793952 * X ^ 8 * S * dS - 7175808 * X ^ 8 - 961920 * X ^ 7 * S ^ 2 + 579312 * X ^ 7 * S * dS - 2317248 * X ^ 7 - 235488 * X ^ 6 * S ^ 2 - 62640 * X ^ 6 * S * dS + 250560 * X ^ 6 + 154992 * X ^ 5 * S ^ 2 - 49824 * X ^ 5 * S * dS + 199296 * X ^ 5 + 44544 * X ^ 4 * S ^ 2 + 5184 * X ^ 4 * S * dS - 20736 * X ^ 4 - 16224 * X ^ 3 * S ^ 2 + 432 * X ^ 3 * S * dS - 1728 * X ^ 3 + 1248 * X ^ 2 * S ^ 2 - 48 * X ^ 2 * S * dS + 192 * X ^ 2 - 16 * X * S ^ 2) * hS1' + (983040 * X ^ 10 - 81920 * X ^ 9 * S ^ 2 + 4767744 * X ^ 9 - 231424 * X ^ 8 * S ^ 2 + 9083904 * X ^ 8 - 197120 * X ^ 7 * S ^ 2 + 8311296 * X ^ 7 - 101632 * X ^ 6 * S ^ 2 + 3356160 * X ^ 6 - 196736 * X ^ 5 * S ^ 2 + 168960 * X ^ 5 - 200704 * X ^ 4 * S ^ 2 - 178176 * X ^ 4 - 47360 * X ^ 3 * S ^ 2 - 1536 * X ^ 3 + 10496 * X ^ 2 * S ^ 2 + 1536 * X ^ 2 - 128 * X * S ^ 2) * hS0'
  have hL : (C (-1 : ℚ) * (X * dA) + C (3 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (12 : ℚ) * A + C (-20 : ℚ) * (X * dA) + C (-21 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-60 : ℚ) * A + C (-100 : ℚ) * (X * dA) + C (-24 : ℚ) * (X * (X * d2A))) = C (8 : ℚ) * X ^ 1 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 2)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a116881

theorem OMA.solution : type_of% @OMA.S_oeis_a116881.main :=
  OMA.S_oeis_a116881.main_proof
