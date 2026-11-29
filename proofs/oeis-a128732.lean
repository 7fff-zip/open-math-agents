import OMAStatements.S_oeis_a128732

/-!
Proof of the conjectured recurrence for OEIS A128732.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a128732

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
    (6 * (n : ℚ) ^ 2 - 2 * (n : ℚ)) * a n + (-39 * (n : ℚ) ^ 2 + 37 * (n : ℚ)) * a (n - 1)
      + (48 * (n : ℚ) ^ 2 - 88 * (n : ℚ) - 60) * a (n - 2)
      + (-15 * (n : ℚ) ^ 2 + 35 * (n : ℚ) + 30) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 4 - 22 * X + 10 * X ^ 2 with hDdef
  set A : ℚ⟦X⟧ := (-1 + 5 * X + (1 - 2 * X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 6 * X + 5 * X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -1 + 5 * X + (1 - 2 * X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (10 * X ^ 2 * A - 22 * X * A + 4 * A) = (-2 * X * S + 5 * X + S - 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (5 * X ^ 2 - 6 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (10 * X ^ 2 * dA - 22 * X * dA + 4 * dA) = (-20 * X * A - 2 * X * dS + 22 * A - 2 * S + dS + 5) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (10 * X - 6) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (10 * X ^ 2 * d2A - 22 * X * d2A + 4 * d2A) = (-40 * X * dA - 2 * X * d2S - 20 * A + 44 * dA - 4 * dS + d2S) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 + 10) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((-15 * X ^ 5 * d2A - 70 * X ^ 4 * dA + 48 * X ^ 4 * d2A + 152 * X ^ 3 * dA - 39 * X ^ 3 * d2A - 44 * X ^ 2 * A - 80 * X ^ 2 * dA + 6 * X ^ 2 * d2A - 2 * X * A + 4 * X * dA) - (20 * X ^ 2)) = 0 := by
    rw [hDdef]
    linear_combination (-12000 * X ^ 9 * S ^ 3 + 91200 * X ^ 8 * S ^ 3 - 267840 * X ^ 7 * S ^ 3 + 379776 * X ^ 6 * S ^ 3 - 266592 * X ^ 5 * S ^ 3 + 88128 * X ^ 4 * S ^ 3 - 13440 * X ^ 3 * S ^ 3 + 768 * X ^ 2 * S ^ 3) * hA2' + (-8000 * X ^ 8 * S ^ 3 + 56000 * X ^ 7 * S ^ 3 - 147840 * X ^ 6 * S ^ 3 + 183872 * X ^ 5 * S ^ 3 - 115136 * X ^ 4 * S ^ 3 + 41088 * X ^ 3 * S ^ 3 - 7424 * X ^ 2 * S ^ 3 + 512 * X * S ^ 3) * hA1' + (40000 * X ^ 7 * S ^ 3 - 259200 * X ^ 6 * S ^ 3 + 599040 * X ^ 5 * S ^ 3 - 573760 * X ^ 4 * S ^ 3 + 201600 * X ^ 3 * S ^ 3 - 34560 * X ^ 2 * S ^ 3 + 2560 * X * S ^ 3) * hA0' + (12000 * X ^ 10 * S ^ 2 - 97200 * X ^ 9 * S ^ 2 + 313440 * X ^ 8 * S ^ 2 - 513696 * X ^ 7 * S ^ 2 + 456480 * X ^ 6 * S ^ 2 - 221424 * X ^ 5 * S ^ 2 + 57504 * X ^ 4 * S ^ 2 - 7488 * X ^ 3 * S ^ 2 + 384 * X ^ 2 * S ^ 2) * hS2' + (-60000 * X ^ 11 - 12000 * X ^ 10 * S * dS + 522000 * X ^ 10 + 32000 * X ^ 9 * S ^ 2 + 97200 * X ^ 9 * S * dS - 1858800 * X ^ 9 - 242400 * X ^ 8 * S ^ 2 - 313440 * X ^ 8 * S * dS + 3508800 * X ^ 8 + 711520 * X ^ 7 * S ^ 2 + 513696 * X ^ 7 * S * dS - 3823488 * X ^ 7 - 1017344 * X ^ 6 * S ^ 2 - 456480 * X ^ 6 * S * dS + 2476560 * X ^ 6 + 740256 * X ^ 5 * S ^ 2 + 221424 * X ^ 5 * S * dS - 951792 * X ^ 5 - 274912 * X ^ 4 * S ^ 2 - 57504 * X ^ 4 * S * dS + 209952 * X ^ 4 + 54848 * X ^ 3 * S ^ 2 + 7488 * X ^ 3 * S * dS - 24384 * X ^ 3 - 5760 * X ^ 2 * S ^ 2 - 384 * X ^ 2 * S * dS + 1152 * X ^ 2 + 256 * X * S ^ 2) * hS1' + (120000 * X ^ 10 - 972000 * X ^ 9 - 64000 * X ^ 8 * S ^ 2 + 3153600 * X ^ 8 + 446400 * X ^ 7 * S ^ 2 - 5269440 * X ^ 7 - 1161600 * X ^ 6 * S ^ 2 + 4903488 * X ^ 6 + 1378816 * X ^ 5 * S ^ 2 - 2603232 * X ^ 5 - 746688 * X ^ 4 * S ^ 2 + 770880 * X ^ 4 + 188544 * X ^ 3 * S ^ 2 - 116352 * X ^ 3 - 24832 * X ^ 2 * S ^ 2 + 6912 * X ^ 2 + 1536 * X * S ^ 2) * hS0'
  have hL : (C (4 : ℚ) * (X * dA) + C (6 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-2 : ℚ) * A + C (-80 : ℚ) * (X * dA) + C (-39 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-44 : ℚ) * A + C (152 : ℚ) * (X * dA) + C (48 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-70 : ℚ) * (X * dA) + C (-15 : ℚ) * (X * (X * d2A))) = C (20 : ℚ) * X ^ 2 := by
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

end OMA.S_oeis_a128732

theorem OMA.solution : type_of% @OMA.S_oeis_a128732.main :=
  OMA.S_oeis_a128732.main_proof
