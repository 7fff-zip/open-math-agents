import OMAStatements.S_oeis_a217711

/-!
Proof of the conjectured recurrence for OEIS A217711.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a217711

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

theorem main_proof : ∀ n : ℕ, 7 ≤ n →
    (-25 * (n : ℚ) ^ 2 + 3289 * (n : ℚ) + 3314) * a n
      + (-25 * (n : ℚ) ^ 2 - 47230 * (n : ℚ)) * a (n - 1)
      + (1188 * (n : ℚ) ^ 2 + 257726 * (n : ℚ) - 285226) * a (n - 2)
      + (-1904 * (n : ℚ) ^ 2 - 627680 * (n : ℚ) + 1406208) * a (n - 3)
      + (-3392 * (n : ℚ) ^ 2 + 567840 * (n : ℚ) - 1945888) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 - 24 * X + 96 * X ^ 2 - 128 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (-1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4 + (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 4 * X := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -1 + 12 * X - 52 * X ^ 2 + 88 * X ^ 3 - 32 * X ^ 4 + (1 - 10 * X + 34 * X ^ 2 - 36 * X ^ 3) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-128 * X ^ 3 * A + 96 * X ^ 2 * A - 24 * X * A + 2 * A) = (-32 * X ^ 4 - 36 * X ^ 3 * S + 88 * X ^ 3 + 34 * X ^ 2 * S - 52 * X ^ 2 - 10 * X * S + 12 * X + S - 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-4 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-128 * X ^ 3 * dA + 96 * X ^ 2 * dA - 24 * X * dA + 2 * dA) = (-36 * X ^ 3 * dS - 128 * X ^ 3 + 384 * X ^ 2 * A - 108 * X ^ 2 * S + 34 * X ^ 2 * dS + 264 * X ^ 2 - 192 * X * A + 68 * X * S - 10 * X * dS - 104 * X + 24 * A - 10 * S + dS + 12) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (-128 * X ^ 3 * d2A + 96 * X ^ 2 * d2A - 24 * X * d2A + 2 * d2A) = (-36 * X ^ 3 * d2S + 768 * X ^ 2 * dA - 216 * X ^ 2 * dS + 34 * X ^ 2 * d2S - 384 * X ^ 2 + 768 * X * A - 216 * X * S - 384 * X * dA + 136 * X * dS - 10 * X * d2S + 528 * X - 192 * A + 68 * S + 48 * dA - 20 * dS + d2S - 104) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((-3392 * X ^ 6 * d2A + 544096 * X ^ 5 * dA - 1904 * X ^ 5 * d2A - 272896 * X ^ 4 * A - 637200 * X ^ 4 * dA + 1188 * X ^ 4 * d2A + 143232 * X ^ 3 * A + 261290 * X ^ 3 * dA - 25 * X ^ 3 * d2A - 26312 * X ^ 2 * A - 47255 * X ^ 2 * dA - 25 * X ^ 2 * d2A + 3314 * X * dA) - (67800 * X ^ 5 + 12956 * X ^ 4)) = 0 := by
    rw [hDdef]
    linear_combination (-444596224 * X ^ 12 * S ^ 3 + 417333248 * X ^ 11 * S ^ 3 + 113246208 * X ^ 10 * S ^ 3 - 331874304 * X ^ 9 * S ^ 3 + 199557120 * X ^ 8 * S ^ 3 - 58834944 * X ^ 7 * S ^ 3 + 8429568 * X ^ 6 * S ^ 3 - 141312 * X ^ 5 * S ^ 3 - 134784 * X ^ 4 * S ^ 3 + 18400 * X ^ 3 * S ^ 3 - 800 * X ^ 2 * S ^ 3) * hA2' + (73983328256 * X ^ 11 * S ^ 3 - 192329809920 * X ^ 10 * S ^ 3 + 225246183424 * X ^ 9 * S ^ 3 - 156444262400 * X ^ 8 * S ^ 3 + 71340064768 * X ^ 7 * S ^ 3 - 22311919616 * X ^ 6 * S ^ 3 + 4845783040 * X ^ 5 * S ^ 3 - 721496576 * X ^ 4 * S ^ 3 + 70469440 * X ^ 3 * S ^ 3 - 4076512 * X ^ 2 * S ^ 3 + 106048 * X * S ^ 3) * hA1' + (-255051431936 * X ^ 10 * S ^ 3 + 592758964224 * X ^ 9 * S ^ 3 - 611937157120 * X ^ 8 * S ^ 3 + 368292069376 * X ^ 7 * S ^ 3 - 142401552384 * X ^ 6 * S ^ 3 + 36682010624 * X ^ 5 * S ^ 3 - 6294987776 * X ^ 4 * S ^ 3 + 693960960 * X ^ 3 * S ^ 3 - 44593024 * X ^ 2 * S ^ 3 + 1272576 * X * S ^ 3) * hA0' + (8002732032 * X ^ 15 * S ^ 2 - 15070134272 * X ^ 14 * S ^ 2 + 7279214592 * X ^ 13 * S ^ 2 + 5589958656 * X ^ 12 * S ^ 2 - 9591455744 * X ^ 11 * S ^ 2 + 6167494656 * X ^ 10 * S ^ 2 - 2315649024 * X ^ 9 * S ^ 2 + 539799552 * X ^ 8 * S ^ 2 - 71541504 * X ^ 7 * S ^ 2 + 2298816 * X ^ 6 * S ^ 2 + 930464 * X ^ 5 * S ^ 2 - 172992 * X ^ 4 * S ^ 2 + 13200 * X ^ 3 * S ^ 2 - 400 * X ^ 2 * S ^ 2) * hS2' + (-8002732032 * X ^ 15 * S * dS + 16005464064 * X ^ 15 - 1283683516416 * X ^ 14 * S ^ 2 + 15070134272 * X ^ 14 * S * dS - 30140268544 * X ^ 14 + 4644348624896 * X ^ 13 * S ^ 2 - 7279214592 * X ^ 13 * S * dS + 14558429184 * X ^ 13 - 7673360678912 * X ^ 12 * S ^ 2 - 5589958656 * X ^ 12 * S * dS + 11179917312 * X ^ 12 + 7683192389632 * X ^ 11 * S ^ 2 + 9591455744 * X ^ 11 * S * dS - 19182911488 * X ^ 11 - 5211321532416 * X ^ 10 * S ^ 2 - 6167494656 * X ^ 10 * S * dS + 12334989312 * X ^ 10 + 2532482859008 * X ^ 9 * S ^ 2 + 2315649024 * X ^ 9 * S * dS - 4631298048 * X ^ 9 - 908355923968 * X ^ 8 * S ^ 2 - 539799552 * X ^ 8 * S * dS + 1079599104 * X ^ 8 + 243771702272 * X ^ 7 * S ^ 2 + 71541504 * X ^ 7 * S * dS - 143083008 * X ^ 7 - 48998114944 * X ^ 6 * S ^ 2 - 2298816 * X ^ 6 * S * dS + 4597632 * X ^ 6 + 7291992704 * X ^ 5 * S ^ 2 - 930464 * X ^ 5 * S * dS + 1860928 * X ^ 5 - 781619616 * X ^ 4 * S ^ 2 + 172992 * X ^ 4 * S * dS - 345984 * X ^ 4 + 57181696 * X ^ 3 * S ^ 2 - 13200 * X ^ 3 * S * dS + 26400 * X ^ 3 - 2560496 * X ^ 2 * S ^ 2 + 400 * X ^ 2 * S * dS - 800 * X ^ 2 + 53024 * X * S ^ 2) * hS1' + (-16005464064 * X ^ 14 + 1287684882432 * X ^ 13 * S ^ 2 + 26138902528 * X ^ 13 - 4328962129920 * X ^ 12 * S ^ 2 - 8023703552 * X ^ 12 + 6593126072320 * X ^ 11 * S ^ 2 - 13185843200 * X ^ 11 - 6031614410752 * X ^ 10 * S ^ 2 + 15886450688 * X ^ 10 + 3699446317056 * X ^ 9 * S ^ 2 - 8363376640 * X ^ 9 - 1605530435584 * X ^ 8 * S ^ 2 + 2540453888 * X ^ 8 + 506338201600 * X ^ 7 * S ^ 2 - 444485632 * X ^ 7 - 117076030464 * X ^ 6 * S ^ 2 + 31961600 * X ^ 6 + 19721116928 * X ^ 5 * S ^ 2 + 3392768 * X ^ 5 - 2362561664 * X ^ 4 * S ^ 2 - 1012736 * X ^ 4 + 191232384 * X ^ 3 * S ^ 2 + 92800 * X ^ 3 - 9396800 * X ^ 2 * S ^ 2 - 3200 * X ^ 2 + 212096 * X * S ^ 2) * hS0'
  have hL : (C (3314 : ℚ) * (X * dA) + C (-25 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-47255 : ℚ) * (X * dA) + C (-25 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-26312 : ℚ) * A + C (261290 : ℚ) * (X * dA) + C (1188 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (143232 : ℚ) * A + C (-637200 : ℚ) * (X * dA) + C (-1904 : ℚ) * (X * (X * d2A))) + X ^ 4 * (C (-272896 : ℚ) * A + C (544096 : ℚ) * (X * dA) + C (-3392 : ℚ) * (X * (X * d2A))) = C (12956 : ℚ) * X ^ 4 + C (67800 : ℚ) * X ^ 5 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 8)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a217711

theorem OMA.solution : type_of% @OMA.S_oeis_a217711.main :=
  OMA.S_oeis_a217711.main_proof
