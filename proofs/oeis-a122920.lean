import OMAStatements.S_oeis_a122920

/-!
Proof of the conjectured recurrence for OEIS A122920.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a122920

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
    (2 * (n : ℚ) ^ 2 + 6 * (n : ℚ)) * a n + (-7 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 4) * a (n - 1)
      + (-4 * (n : ℚ) ^ 2 - 6 * (n : ℚ) - 2) * a (n - 2) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 4 + 2 * X with hDdef
  set A : ℚ⟦X⟧ := (1 - 3 * X + 2 * X ^ 3 + (-1 + X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 4 * X := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = 1 - 3 * X + 2 * X ^ 3 + (-1 + X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (2 * X * A + 4 * A) = (2 * X ^ 3 + X * S - 3 * X - S + 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-4 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (2 * X * dA + 4 * dA) = (6 * X ^ 2 + X * dS - 2 * A + S - dS - 3) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (2 * X * d2A + 4 * d2A) = (X * d2S + 12 * X - 4 * dA + 2 * dS - d2S) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((-4 * X ^ 4 * d2A - 2 * X ^ 3 * dA - 7 * X ^ 3 * d2A + 12 * X ^ 2 * dA + 2 * X ^ 2 * d2A - 14 * X * A - 4 * X * dA) - (-12 * X ^ 4)) = 0 := by
    rw [hDdef]
    linear_combination (-128 * X ^ 6 * S ^ 3 - 736 * X ^ 5 * S ^ 3 - 1344 * X ^ 4 * S ^ 3 - 640 * X ^ 3 * S ^ 3 + 256 * X ^ 2 * S ^ 3) * hA2' + (192 * X ^ 5 * S ^ 3 + 1088 * X ^ 4 * S ^ 3 + 1920 * X ^ 3 * S ^ 3 + 768 * X ^ 2 * S ^ 3 - 512 * X * S ^ 3) * hA1' + (-192 * X ^ 4 * S ^ 3 - 1152 * X ^ 3 * S ^ 3 - 2304 * X ^ 2 * S ^ 3 - 1536 * X * S ^ 3) * hA0' + (-64 * X ^ 7 * S ^ 2 - 304 * X ^ 6 * S ^ 2 - 304 * X ^ 5 * S ^ 2 + 352 * X ^ 4 * S ^ 2 + 448 * X ^ 3 * S ^ 2 - 128 * X ^ 2 * S ^ 2) * hS2' + (64 * X ^ 7 * S * dS - 128 * X ^ 7 - 32 * X ^ 6 * S ^ 2 + 304 * X ^ 6 * S * dS - 608 * X ^ 6 - 288 * X ^ 5 * S ^ 2 + 304 * X ^ 5 * S * dS - 608 * X ^ 5 - 928 * X ^ 4 * S ^ 2 - 352 * X ^ 4 * S * dS + 704 * X ^ 4 - 1216 * X ^ 3 * S ^ 2 - 448 * X ^ 3 * S * dS + 896 * X ^ 3 - 384 * X ^ 2 * S ^ 2 + 128 * X ^ 2 * S * dS - 256 * X ^ 2 + 256 * X * S ^ 2) * hS1' + (128 * X ^ 6 + 640 * X ^ 5 + 128 * X ^ 4 * S ^ 2 + 768 * X ^ 4 + 768 * X ^ 3 * S ^ 2 - 512 * X ^ 3 + 1536 * X ^ 2 * S ^ 2 - 1024 * X ^ 2 + 1024 * X * S ^ 2) * hS0'
  have hL : (C (-4 : ℚ) * (X * dA) + C (2 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-14 : ℚ) * A + C (12 : ℚ) * (X * dA) + C (-7 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-2 : ℚ) * (X * dA) + C (-4 : ℚ) * (X * (X * d2A))) = C (-12 : ℚ) * X ^ 4 := by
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

end OMA.S_oeis_a122920

theorem OMA.solution : type_of% @OMA.S_oeis_a122920.main :=
  OMA.S_oeis_a122920.main_proof
