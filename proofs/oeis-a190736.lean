import OMAStatements.S_oeis_a190736

/-!
Proof of the conjectured recurrence for OEIS A190736.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a190736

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

theorem main_proof : ∀ n : ℕ, 5 ≤ n →
    (11 * (n : ℚ) ^ 2 - 35 * (n : ℚ)) * a n
      + (-99 * (n : ℚ) ^ 2 + 447 * (n : ℚ) - 408) * a (n - 1)
      + (154 * (n : ℚ) ^ 2 - 754 * (n : ℚ) + 792) * a (n - 2)
      + (-209 * (n : ℚ) ^ 2 + 1061 * (n : ℚ) - 1200) * a (n - 3)
      + (-132 * (n : ℚ) + 360) * a (n - 4)
      + (44 * (n : ℚ) ^ 2 - 272 * (n : ℚ) + 384) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 - 2 * X + 4 * X ^ 2 + 2 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (4 - 5 * X - 2 * X ^ 2 + (-2 - X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 8 * X + 4 * X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = 4 - 5 * X - 2 * X ^ 2 + (-2 - X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (2 * X ^ 3 * A + 4 * X ^ 2 * A - 2 * X * A + 2 * A) = (-2 * X ^ 2 - X * S - 5 * X - 2 * S + 4) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (4 * X ^ 2 - 8 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (2 * X ^ 3 * dA + 4 * X ^ 2 * dA - 2 * X * dA + 2 * dA) = (-6 * X ^ 2 * A - 8 * X * A - X * dS - 4 * X + 2 * A - S - 2 * dS - 5) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (8 * X - 8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (2 * X ^ 3 * d2A + 4 * X ^ 2 * d2A - 2 * X * d2A + 2 * d2A) = (-12 * X ^ 2 * dA - 12 * X * A - 16 * X * dA - X * d2S - 8 * A + 4 * dA - 2 * dS - 2 * d2S - 4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 + 8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((44 * X ^ 7 * d2A + 212 * X ^ 6 * dA + 124 * X ^ 5 * A - 132 * X ^ 5 * dA - 209 * X ^ 5 * d2A - 168 * X ^ 4 * A - 402 * X ^ 4 * dA + 154 * X ^ 4 * d2A + 102 * X ^ 3 * A + 16 * X ^ 3 * dA - 99 * X ^ 3 * d2A - 100 * X ^ 2 * A + 150 * X ^ 2 * dA + 11 * X ^ 2 * d2A - 60 * X * A - 24 * X * dA) - (54 * X ^ 3 - 102 * X ^ 2 - 108 * X)) = 0 := by
    rw [hDdef]
    linear_combination (1408 * X ^ 13 * S ^ 3 + 5632 * X ^ 12 * S ^ 3 - 3872 * X ^ 11 * S ^ 3 - 24640 * X ^ 10 * S ^ 3 + 10208 * X ^ 9 * S ^ 3 + 8096 * X ^ 8 * S ^ 3 - 46816 * X ^ 7 * S ^ 3 + 45056 * X ^ 6 * S ^ 3 - 33088 * X ^ 5 * S ^ 3 + 13024 * X ^ 4 * S ^ 3 - 3872 * X ^ 3 * S ^ 3 + 352 * X ^ 2 * S ^ 3) * hA2' + (-1664 * X ^ 12 * S ^ 3 - 5248 * X ^ 11 * S ^ 3 + 12672 * X ^ 10 * S ^ 3 + 39680 * X ^ 9 * S ^ 3 - 16640 * X ^ 8 * S ^ 3 - 4992 * X ^ 7 * S ^ 3 + 71168 * X ^ 6 * S ^ 3 - 71552 * X ^ 5 * S ^ 3 + 55296 * X ^ 4 * S ^ 3 - 22784 * X ^ 3 * S ^ 3 + 7040 * X ^ 2 * S ^ 3 - 768 * X * S ^ 3) * hA1' + (512 * X ^ 11 * S ^ 3 + 384 * X ^ 10 * S ^ 3 - 11520 * X ^ 9 * S ^ 3 - 24704 * X ^ 8 * S ^ 3 + 4224 * X ^ 7 * S ^ 3 - 1920 * X ^ 6 * S ^ 3 - 37376 * X ^ 5 * S ^ 3 + 31488 * X ^ 4 * S ^ 3 - 25728 * X ^ 3 * S ^ 3 + 8576 * X ^ 2 * S ^ 3 - 2688 * X * S ^ 3) * hA0' + (-704 * X ^ 14 * S ^ 2 - 4224 * X ^ 13 * S ^ 2 - 3696 * X ^ 12 * S ^ 2 + 16192 * X ^ 11 * S ^ 2 + 19536 * X ^ 10 * S ^ 2 - 14256 * X ^ 9 * S ^ 2 + 15312 * X ^ 8 * S ^ 2 + 24288 * X ^ 7 * S ^ 2 - 28512 * X ^ 6 * S ^ 2 + 26576 * X ^ 5 * S ^ 2 - 11088 * X ^ 4 * S ^ 2 + 3696 * X ^ 3 * S ^ 2 - 352 * X ^ 2 * S ^ 2) * hS2' + (2816 * X ^ 15 + 704 * X ^ 14 * S * dS + 14080 * X ^ 14 - 576 * X ^ 13 * S ^ 2 + 4224 * X ^ 13 * S * dS - 2112 * X ^ 13 - 1344 * X ^ 12 * S ^ 2 + 3696 * X ^ 12 * S * dS - 79552 * X ^ 12 + 2784 * X ^ 11 * S ^ 2 - 16192 * X ^ 11 * S * dS - 13376 * X ^ 11 - 7872 * X ^ 10 * S ^ 2 - 19536 * X ^ 10 * S * dS + 135168 * X ^ 10 - 41568 * X ^ 9 * S ^ 2 + 14256 * X ^ 9 * S * dS - 118272 * X ^ 9 + 11040 * X ^ 8 * S ^ 2 - 15312 * X ^ 8 * S * dS - 35904 * X ^ 8 + 16224 * X ^ 7 * S ^ 2 - 24288 * X ^ 7 * S * dS + 211200 * X ^ 7 - 80448 * X ^ 6 * S ^ 2 + 28512 * X ^ 6 * S * dS - 220352 * X ^ 6 + 76992 * X ^ 5 * S ^ 2 - 26576 * X ^ 5 * S * dS + 150656 * X ^ 5 - 56928 * X ^ 4 * S ^ 2 + 11088 * X ^ 4 * S * dS - 59136 * X ^ 4 + 23136 * X ^ 3 * S ^ 2 - 3696 * X ^ 3 * S * dS + 16192 * X ^ 3 - 7008 * X ^ 2 * S ^ 2 + 352 * X ^ 2 * S * dS - 1408 * X ^ 2 + 768 * X * S ^ 2) * hS1' + (-5632 * X ^ 14 - 33792 * X ^ 13 + 1152 * X ^ 12 * S ^ 2 - 33792 * X ^ 12 + 3840 * X ^ 11 * S ^ 2 + 95744 * X ^ 11 - 1920 * X ^ 10 * S ^ 2 + 67584 * X ^ 10 + 8064 * X ^ 9 * S ^ 2 - 185856 * X ^ 9 + 61824 * X ^ 8 * S ^ 2 + 118272 * X ^ 8 - 1536 * X ^ 7 * S ^ 2 + 118272 * X ^ 7 - 29952 * X ^ 6 * S ^ 2 - 287232 * X ^ 6 + 114816 * X ^ 5 * S ^ 2 + 259072 * X ^ 5 - 92544 * X ^ 4 * S ^ 2 - 152064 * X ^ 4 + 65664 * X ^ 3 * S ^ 2 + 50688 * X ^ 3 - 21504 * X ^ 2 * S ^ 2 - 11264 * X ^ 2 + 6144 * X * S ^ 2) * hS0'
  have hL : (C (-24 : ℚ) * (X * dA) + C (11 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-60 : ℚ) * A + C (150 : ℚ) * (X * dA) + C (-99 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-100 : ℚ) * A + C (16 : ℚ) * (X * dA) + C (154 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (102 : ℚ) * A + C (-402 : ℚ) * (X * dA) + C (-209 : ℚ) * (X * (X * d2A))) + X ^ 4 * (C (-168 : ℚ) * A + C (-132 : ℚ) * (X * dA)) + X ^ 5 * (C (124 : ℚ) * A + C (212 : ℚ) * (X * dA) + C (44 : ℚ) * (X * (X * d2A))) = C (-108 : ℚ) * X ^ 1 + C (-102 : ℚ) * X ^ 2 + C (54 : ℚ) * X ^ 3 := by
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

end OMA.S_oeis_a190736

theorem OMA.solution : type_of% @OMA.S_oeis_a190736.main :=
  OMA.S_oeis_a190736.main_proof
