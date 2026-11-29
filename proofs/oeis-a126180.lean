import OMAStatements.S_oeis_a126180

/-!
Proof of the conjectured recurrence for OEIS A126180.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a126180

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
    (-478 * (n : ℚ) ^ 2 + 1548 * (n : ℚ) + 5008) * a n
      + (4620 * (n : ℚ) ^ 2 - 20937 * (n : ℚ) - 12138) * a (n - 1)
      + (-12902 * (n : ℚ) ^ 2 + 76676 * (n : ℚ) - 77157) * a (n - 2)
      + (8760 * (n : ℚ) ^ 2 - 59835 * (n : ℚ) + 100665) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 - 12 * X + 10 * X ^ 2 with hDdef
  set A : ℚ⟦X⟧ := (-2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4 + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 6 * X + 5 * X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -2 + 21 * X - 73 * X ^ 2 + 99 * X ^ 3 - 45 * X ^ 4 + (2 - 15 * X + 32 * X ^ 2 - 15 * X ^ 3) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (10 * X ^ 2 * A - 12 * X * A + 2 * A) = (-45 * X ^ 4 - 15 * X ^ 3 * S + 99 * X ^ 3 + 32 * X ^ 2 * S - 73 * X ^ 2 - 15 * X * S + 21 * X + 2 * S - 2) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (5 * X ^ 2 - 6 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (10 * X ^ 2 * dA - 12 * X * dA + 2 * dA) = (-15 * X ^ 3 * dS - 180 * X ^ 3 - 45 * X ^ 2 * S + 32 * X ^ 2 * dS + 297 * X ^ 2 - 20 * X * A + 64 * X * S - 15 * X * dS - 146 * X + 12 * A - 15 * S + 2 * dS + 21) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (10 * X - 6) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (10 * X ^ 2 * d2A - 12 * X * d2A + 2 * d2A) = (-15 * X ^ 3 * d2S - 90 * X ^ 2 * dS + 32 * X ^ 2 * d2S - 540 * X ^ 2 - 90 * X * S - 40 * X * dA + 128 * X * dS - 15 * X * d2S + 594 * X - 20 * A + 64 * S + 24 * dA - 30 * dS + 2 * d2S - 146) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 + 10) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((8760 * X ^ 5 * d2A - 33555 * X ^ 4 * dA - 12902 * X ^ 4 * d2A + 49590 * X ^ 3 * A + 63774 * X ^ 3 * dA + 4620 * X ^ 3 * d2A - 77157 * X ^ 2 * A - 25557 * X ^ 2 * dA - 478 * X ^ 2 * d2A + 13419 * X * A + 2982 * X * dA) - (-38484 * X ^ 4 + 18234 * X ^ 3)) = 0 := by
    rw [hDdef]
    linear_combination (7008000 * X ^ 9 * S ^ 3 - 27140800 * X ^ 8 * S ^ 3 + 41362560 * X ^ 7 * S ^ 3 - 31608384 * X ^ 6 * S ^ 3 + 12953088 * X ^ 5 * S ^ 3 - 2890560 * X ^ 4 * S ^ 3 + 331392 * X ^ 3 * S ^ 3 - 15296 * X ^ 2 * S ^ 3) * hA2' + (-54876000 * X ^ 8 * S ^ 3 + 207188800 * X ^ 7 * S ^ 3 - 307173600 * X ^ 6 * S ^ 3 + 227703616 * X ^ 5 * S ^ 3 - 90217248 * X ^ 4 * S ^ 3 + 19425472 * X ^ 3 * S ^ 3 - 2146464 * X ^ 2 * S ^ 3 + 95424 * X * S ^ 3) * hA1' + (135408000 * X ^ 7 * S ^ 3 - 468002400 * X ^ 6 * S ^ 3 + 619697760 * X ^ 5 * S ^ 3 - 391578560 * X ^ 4 * S ^ 3 + 121339968 * X ^ 3 * S ^ 3 - 17866720 * X ^ 2 * S ^ 3 + 1001952 * X * S ^ 3) * hA0' + (-52560000 * X ^ 12 * S ^ 2 + 315684000 * X ^ 11 * S ^ 2 - 797032000 * X ^ 10 * S ^ 2 + 1109427840 * X ^ 9 * S ^ 2 - 940242304 * X ^ 8 * S ^ 2 + 507354048 * X ^ 7 * S ^ 2 - 177490944 * X ^ 6 * S ^ 2 + 40049280 * X ^ 5 * S ^ 2 - 5620736 * X ^ 4 * S ^ 2 + 446112 * X ^ 3 * S ^ 2 - 15296 * X ^ 2 * S ^ 2) * hS2' + (262800000 * X ^ 13 + 52560000 * X ^ 12 * S * dS - 1736100000 * X ^ 12 + 96210000 * X ^ 11 * S ^ 2 - 315684000 * X ^ 11 * S * dS + 4932212000 * X ^ 11 - 762084000 * X ^ 10 * S ^ 2 + 797032000 * X ^ 10 * S * dS - 7938235200 * X ^ 10 + 2326946400 * X ^ 9 * S ^ 2 - 1109427840 * X ^ 9 * S * dS + 8029495040 * X ^ 9 - 3754653600 * X ^ 8 * S ^ 2 + 940242304 * X ^ 8 * S * dS - 5357497152 * X ^ 8 + 3604614080 * X ^ 7 * S ^ 2 - 507354048 * X ^ 7 * S * dS + 2409516864 * X ^ 7 - 2170919136 * X ^ 6 * S ^ 2 + 177490944 * X ^ 6 * S * dS - 732719232 * X ^ 6 + 837034208 * X ^ 5 * S ^ 2 - 40049280 * X ^ 5 * S * dS + 148251520 * X ^ 5 - 205711584 * X ^ 4 * S ^ 2 + 5620736 * X ^ 4 * S * dS - 19092768 * X ^ 4 + 31100912 * X ^ 3 * S ^ 2 - 446112 * X ^ 3 * S * dS + 1414816 * X ^ 3 - 2632704 * X ^ 2 * S ^ 2 + 15296 * X ^ 2 * S * dS - 45888 * X ^ 2 + 95424 * X * S ^ 2) * hS1' + (-525600000 * X ^ 12 + 3156840000 * X ^ 11 - 192420000 * X ^ 10 * S ^ 2 - 8054416000 * X ^ 10 + 1408716000 * X ^ 9 * S ^ 2 + 11498457600 * X ^ 9 - 3856269600 * X ^ 8 * S ^ 2 - 10175840000 * X ^ 8 + 5473212000 * X ^ 7 * S ^ 2 + 5839688832 * X ^ 7 - 4530387552 * X ^ 6 * S ^ 2 - 2205235712 * X ^ 6 + 2289497376 * X ^ 5 * S ^ 2 + 542638080 * X ^ 5 - 711762272 * X ^ 4 * S ^ 2 - 83553280 * X ^ 4 + 132279072 * X ^ 3 * S ^ 2 + 7295808 * X ^ 3 - 13437568 * X ^ 2 * S ^ 2 - 275328 * X ^ 2 + 572544 * X * S ^ 2) * hS0'
  have hL : (C (2982 : ℚ) * (X * dA) + C (-478 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (13419 : ℚ) * A + C (-25557 : ℚ) * (X * dA) + C (4620 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-77157 : ℚ) * A + C (63774 : ℚ) * (X * dA) + C (-12902 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (49590 : ℚ) * A + C (-33555 : ℚ) * (X * dA) + C (8760 : ℚ) * (X * (X * d2A))) = C (18234 : ℚ) * X ^ 3 + C (-38484 : ℚ) * X ^ 4 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 6)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a126180

theorem OMA.solution : type_of% @OMA.S_oeis_a126180.main :=
  OMA.S_oeis_a126180.main_proof
