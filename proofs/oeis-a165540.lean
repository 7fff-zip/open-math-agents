import OMAStatements.S_oeis_a165540

/-!
Proof of the conjectured recurrence for OEIS A165540.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a165540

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
    (14681 * (n : ℚ) ^ 2 + 231997 * (n : ℚ) + 563862) * a n
      + (14681 * (n : ℚ) ^ 2 - 2696783 * (n : ℚ) - 4897218) * a (n - 1)
      + (-888761 * (n : ℚ) ^ 2 + 12771539 * (n : ℚ) + 5490342) * a (n - 2)
      + (3270446 * (n : ℚ) ^ 2 - 29701670 * (n : ℚ) + 26562024) * a (n - 3)
      + (-3817006 * (n : ℚ) ^ 2 + 30805306 * (n : ℚ) - 51779640) * a (n - 4)
      + (1029912 * (n : ℚ) ^ 2 - 8089380 * (n : ℚ) + 15696408) * a (n - 5) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 - 14 * X + 26 * X ^ 2 - 8 * X ^ 3 with hDdef
  set A : ℚ⟦X⟧ := (-2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 4 * X := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = -2 + 21 * X - 78 * X ^ 2 + 122 * X ^ 3 - 77 * X ^ 4 + 20 * X ^ 5 + (2 - 17 * X + 48 * X ^ 2 - 50 * X ^ 3 + 13 * X ^ 4) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (-8 * X ^ 3 * A + 26 * X ^ 2 * A - 14 * X * A + 2 * A) = (20 * X ^ 5 + 13 * X ^ 4 * S - 77 * X ^ 4 - 50 * X ^ 3 * S + 122 * X ^ 3 + 48 * X ^ 2 * S - 78 * X ^ 2 - 17 * X * S + 21 * X + 2 * S - 2) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-4 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (-8 * X ^ 3 * dA + 26 * X ^ 2 * dA - 14 * X * dA + 2 * dA) = (13 * X ^ 4 * dS + 100 * X ^ 4 + 52 * X ^ 3 * S - 50 * X ^ 3 * dS - 308 * X ^ 3 + 24 * X ^ 2 * A - 150 * X ^ 2 * S + 48 * X ^ 2 * dS + 366 * X ^ 2 - 52 * X * A + 96 * X * S - 17 * X * dS - 156 * X + 14 * A - 17 * S + 2 * dS + 21) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (-8 * X ^ 3 * d2A + 26 * X ^ 2 * d2A - 14 * X * d2A + 2 * d2A) = (13 * X ^ 4 * d2S + 104 * X ^ 3 * dS - 50 * X ^ 3 * d2S + 400 * X ^ 3 + 156 * X ^ 2 * S + 48 * X ^ 2 * dA - 300 * X ^ 2 * dS + 48 * X ^ 2 * d2S - 924 * X ^ 2 + 48 * X * A - 300 * X * S - 104 * X * dA + 192 * X * dS - 17 * X * d2S + 732 * X - 52 * A + 96 * S + 28 * dA - 34 * dS + 2 * d2S - 156) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((1029912 * X ^ 7 * d2A - 2939820 * X ^ 6 * dA - 3817006 * X ^ 6 * d2A + 3637296 * X ^ 5 * A + 19354288 * X ^ 5 * dA + 3270446 * X ^ 5 * d2A - 24791340 * X ^ 4 * A - 26431224 * X ^ 4 * dA - 888761 * X ^ 4 * d2A + 26562024 * X ^ 3 * A + 13660300 * X ^ 3 * dA + 14681 * X ^ 3 * d2A - 8169958 * X ^ 2 * A - 2740826 * X ^ 2 * dA + 14681 * X ^ 2 * d2A + 555072 * X * A + 158592 * X * dA) - (456300 * X ^ 7 - 14661846 * X ^ 6 + 19419476 * X ^ 5 - 6768780 * X ^ 4 + 563862 * X ^ 3)) = 0 := by
    rw [hDdef]
    linear_combination (527314944 * X ^ 13 * S ^ 3 - 5381854208 * X ^ 12 * S ^ 3 + 21792830720 * X ^ 11 * S ^ 3 - 45083398080 * X ^ 10 * S ^ 3 + 52191709760 * X ^ 9 * S ^ 3 - 35946947552 * X ^ 8 * S ^ 3 + 15052557984 * X ^ 7 * S ^ 3 - 3703887680 * X ^ 6 * S ^ 3 + 448793120 * X ^ 5 * S ^ 3 + 216960 * X ^ 4 * S ^ 3 - 6107296 * X ^ 3 * S ^ 3 + 469792 * X ^ 2 * S ^ 3) * hA2' + (-4669077504 * X ^ 12 * S ^ 3 + 48556694528 * X ^ 11 * S ^ 3 - 202333816704 * X ^ 10 * S ^ 3 + 438048029184 * X ^ 9 * S ^ 3 - 545487928064 * X ^ 8 * S ^ 3 + 420257473536 * X ^ 7 * S ^ 3 - 209313779328 * X ^ 6 * S ^ 3 + 68627511296 * X ^ 5 * S ^ 3 - 14708687616 * X ^ 4 * S ^ 3 + 1981748736 * X ^ 3 * S ^ 3 - 152178560 * X ^ 2 * S ^ 3 + 5074944 * X * S ^ 3) * hA1' + (12705638400 * X ^ 11 * S ^ 3 - 129857637888 * X ^ 10 * S ^ 3 + 526926290688 * X ^ 9 * S ^ 3 - 1093707739008 * X ^ 8 * S ^ 3 + 1273807260288 * X ^ 7 * S ^ 3 - 888555045888 * X ^ 6 * S ^ 3 + 384326646912 * X ^ 5 * S ^ 3 - 103398861312 * X ^ 4 * S ^ 3 + 16715140992 * X ^ 3 * S ^ 3 - 1470851712 * X ^ 2 * S ^ 3 + 53286912 * X * S ^ 3) * hA0' + (3427547136 * X ^ 17 * S ^ 2 - 48164925952 * X ^ 16 * S ^ 2 + 288855313536 * X ^ 15 * S ^ 2 - 971509533536 * X ^ 14 * S ^ 2 + 2035632078432 * X ^ 13 * S ^ 2 - 2811070372336 * X ^ 12 * S ^ 2 + 2654118064336 * X ^ 11 * S ^ 2 - 1751828891808 * X ^ 10 * S ^ 2 + 814516502848 * X ^ 9 * S ^ 2 - 264005412496 * X ^ 8 * S ^ 2 + 57261516720 * X ^ 7 * S ^ 2 - 7357686112 * X ^ 6 * S ^ 2 + 288629056 * X ^ 5 * S ^ 2 + 63403984 * X ^ 4 * S ^ 2 - 10100528 * X ^ 3 * S ^ 2 + 469792 * X ^ 2 * S ^ 2) * hS2' + (-3427547136 * X ^ 17 * S * dS + 6855094272 * X ^ 17 - 2928626688 * X ^ 16 * S ^ 2 + 48164925952 * X ^ 16 * S * dS - 96329851904 * X ^ 16 + 73391791616 * X ^ 15 * S ^ 2 - 288855313536 * X ^ 15 * S * dS + 577710627072 * X ^ 15 - 650017468608 * X ^ 14 * S ^ 2 + 971509533536 * X ^ 14 * S * dS - 1943019067072 * X ^ 14 + 2971821768576 * X ^ 13 * S ^ 2 - 2035632078432 * X ^ 13 * S * dS + 4071264156864 * X ^ 13 - 8110202953728 * X ^ 12 * S ^ 2 + 2811070372336 * X ^ 12 * S * dS - 5622140744672 * X ^ 12 + 14253936541888 * X ^ 11 * S ^ 2 - 2654118064336 * X ^ 11 * S * dS + 5308236128672 * X ^ 11 - 16932831690048 * X ^ 10 * S ^ 2 + 1751828891808 * X ^ 10 * S * dS - 3503657783616 * X ^ 10 + 14051146201344 * X ^ 9 * S ^ 2 - 814516502848 * X ^ 9 * S * dS + 1629033005696 * X ^ 9 - 8317437339808 * X ^ 8 * S ^ 2 + 264005412496 * X ^ 8 * S * dS - 528010824992 * X ^ 8 + 3548309037024 * X ^ 7 * S ^ 2 - 57261516720 * X ^ 7 * S * dS + 114523033440 * X ^ 7 - 1090488900480 * X ^ 6 * S ^ 2 + 7357686112 * X ^ 6 * S * dS - 14715372224 * X ^ 6 + 238382645536 * X ^ 5 * S ^ 2 - 288629056 * X ^ 5 * S * dS + 577258112 * X ^ 5 - 35993168448 * X ^ 4 * S ^ 2 - 63403984 * X ^ 4 * S * dS + 126807968 * X ^ 4 + 3545989216 * X ^ 3 * S ^ 2 + 10100528 * X ^ 3 * S * dS - 20201056 * X ^ 3 - 203302048 * X ^ 2 * S ^ 2 - 469792 * X ^ 2 * S * dS + 939584 * X ^ 2 + 5074944 * X * S ^ 2) * hS1' + (-6855094272 * X ^ 16 + 4642400256 * X ^ 15 * S ^ 2 + 94616078336 * X ^ 15 - 95885211136 * X ^ 14 * S ^ 2 - 554056607488 * X ^ 14 + 764560317696 * X ^ 13 * S ^ 2 + 1804504915200 * X ^ 13 - 3231807917952 * X ^ 12 * S ^ 2 - 3620137928064 * X ^ 12 + 8207285456256 * X ^ 11 * S ^ 2 + 4717106262656 * X ^ 11 - 13381391743488 * X ^ 10 * S ^ 2 - 4128959563008 * X ^ 10 + 14619723644928 * X ^ 9 * S ^ 2 + 2471417892864 * X ^ 9 - 11014069763328 * X ^ 8 * S ^ 2 - 1011178532480 * X ^ 8 + 5816714532096 * X ^ 7 * S ^ 2 + 275216191872 * X ^ 7 - 2162934451968 * X ^ 6 * S ^ 2 - 45718985472 * X ^ 6 + 561185033856 * X ^ 5 * S ^ 2 + 3285625856 * X ^ 5 - 98907793536 * X ^ 4 * S ^ 2 + 244148352 * X ^ 4 + 11205182976 * X ^ 3 * S ^ 2 - 65770880 * X ^ 3 - 728250752 * X ^ 2 * S ^ 2 + 3758336 * X ^ 2 + 20299776 * X * S ^ 2) * hS0'
  have hL : (C (158592 : ℚ) * (X * dA) + C (14681 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (555072 : ℚ) * A + C (-2740826 : ℚ) * (X * dA) + C (14681 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-8169958 : ℚ) * A + C (13660300 : ℚ) * (X * dA) + C (-888761 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (26562024 : ℚ) * A + C (-26431224 : ℚ) * (X * dA) + C (3270446 : ℚ) * (X * (X * d2A))) + X ^ 4 * (C (-24791340 : ℚ) * A + C (19354288 : ℚ) * (X * dA) + C (-3817006 : ℚ) * (X * (X * d2A))) + X ^ 5 * (C (3637296 : ℚ) * A + C (-2939820 : ℚ) * (X * dA) + C (1029912 : ℚ) * (X * (X * d2A))) = C (563862 : ℚ) * X ^ 3 + C (-6768780 : ℚ) * X ^ 4 + C (19419476 : ℚ) * X ^ 5 + C (-14661846 : ℚ) * X ^ 6 + C (456300 : ℚ) * X ^ 7 := by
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

end OMA.S_oeis_a165540

theorem OMA.solution : type_of% @OMA.S_oeis_a165540.main :=
  OMA.S_oeis_a165540.main_proof
