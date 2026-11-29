import OMAStatements.S_oeis_a157418

/-!
Proof of the conjectured recurrence for OEIS A157418.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a157418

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
    (7 * (n : ℚ) ^ 2 - 29 * (n : ℚ)) * a n
      + (-21 * (n : ℚ) ^ 2 + 136 * (n : ℚ) - 192) * a (n - 1)
      + (-56 * (n : ℚ) ^ 2 + 330 * (n : ℚ) - 420) * a (n - 2)
      + (-28 * (n : ℚ) ^ 2 + 172 * (n : ℚ) - 264) * a (n - 3) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 + 4 * X + 2 * X ^ 2 with hDdef
  set A : ℚ⟦X⟧ := (2 - X - 2 * X ^ 2 + (-2 - X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 4 * X - 4 * X ^ 2 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = 2 - X - 2 * X ^ 2 + (-2 - X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (2 * X ^ 2 * A + 4 * X * A + 2 * A) = (-2 * X ^ 2 - X * S - X - 2 * S + 2) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (-4 * X ^ 2 - 4 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (2 * X ^ 2 * dA + 4 * X * dA + 2 * dA) = (-4 * X * A - X * dS - 4 * X - 4 * A - S - 2 * dS - 1) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (-8 * X - 4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (2 * X ^ 2 * d2A + 4 * X * d2A + 2 * d2A) = (-8 * X * dA - X * d2S - 4 * A - 8 * dA - 2 * dS - 2 * d2S - 4) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (-2 * dS ^ 2 - 8) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((-28 * X ^ 5 * d2A - 24 * X ^ 4 * dA - 56 * X ^ 4 * d2A + 50 * X ^ 3 * dA - 21 * X ^ 3 * d2A + 16 * X ^ 2 * A + 73 * X ^ 2 * dA + 7 * X ^ 2 * d2A - 77 * X * A - 22 * X * dA) - (-64 * X ^ 2 - 22 * X)) = 0 := by
    rw [hDdef]
    linear_combination (-896 * X ^ 9 * S ^ 3 - 5376 * X ^ 8 * S ^ 3 - 13216 * X ^ 7 * S ^ 3 - 16800 * X ^ 6 * S ^ 3 - 11200 * X ^ 5 * S ^ 3 - 3136 * X ^ 4 * S ^ 3 + 224 * X ^ 3 * S ^ 3 + 224 * X ^ 2 * S ^ 3) * hA2' + (2816 * X ^ 8 * S ^ 3 + 16448 * X ^ 7 * S ^ 3 + 39072 * X ^ 6 * S ^ 3 + 47424 * X ^ 5 * S ^ 3 + 29376 * X ^ 4 * S ^ 3 + 6720 * X ^ 3 * S ^ 3 - 1376 * X ^ 2 * S ^ 3 - 704 * X * S ^ 3) * hA1' + (-3840 * X ^ 7 * S ^ 3 - 19584 * X ^ 6 * S ^ 3 - 40992 * X ^ 5 * S ^ 3 - 44928 * X ^ 4 * S ^ 3 - 27072 * X ^ 3 * S ^ 3 - 8448 * X ^ 2 * S ^ 3 - 1056 * X * S ^ 3) * hA0' + (448 * X ^ 10 * S ^ 2 + 3584 * X ^ 9 * S ^ 2 + 11984 * X ^ 8 * S ^ 2 + 21616 * X ^ 7 * S ^ 2 + 22400 * X ^ 6 * S ^ 2 + 12768 * X ^ 5 * S ^ 2 + 3024 * X ^ 4 * S ^ 2 - 336 * X ^ 3 * S ^ 2 - 224 * X ^ 2 * S ^ 2) * hS2' + (1792 * X ^ 11 - 448 * X ^ 10 * S * dS + 15232 * X ^ 10 - 512 * X ^ 9 * S ^ 2 - 3584 * X ^ 9 * S * dS + 55104 * X ^ 9 - 5664 * X ^ 8 * S ^ 2 - 11984 * X ^ 8 * S * dS + 110432 * X ^ 8 - 22768 * X ^ 7 * S ^ 2 - 21616 * X ^ 7 * S * dS + 132832 * X ^ 7 - 45984 * X ^ 6 * S ^ 2 - 22400 * X ^ 6 * S * dS + 95872 * X ^ 6 - 50912 * X ^ 5 * S ^ 2 - 12768 * X ^ 5 * S * dS + 37632 * X ^ 5 - 29600 * X ^ 4 * S ^ 2 - 3024 * X ^ 4 * S * dS + 4704 * X ^ 4 - 6256 * X ^ 3 * S ^ 2 + 336 * X ^ 3 * S * dS - 1568 * X ^ 3 + 1504 * X ^ 2 * S ^ 2 + 224 * X ^ 2 * S * dS - 448 * X ^ 2 + 704 * X * S ^ 2) * hS1' + (-3584 * X ^ 10 - 28672 * X ^ 9 + 1024 * X ^ 8 * S ^ 2 - 97664 * X ^ 8 + 10816 * X ^ 7 * S ^ 2 - 185472 * X ^ 7 + 41088 * X ^ 6 * S ^ 2 - 215040 * X ^ 6 + 79488 * X ^ 5 * S ^ 2 - 155904 * X ^ 5 + 87552 * X ^ 4 * S ^ 2 - 68992 * X ^ 4 + 55872 * X ^ 3 * S ^ 2 - 17024 * X ^ 3 + 19328 * X ^ 2 * S ^ 2 - 1792 * X ^ 2 + 2816 * X * S ^ 2) * hS0'
  have hL : (C (-22 : ℚ) * (X * dA) + C (7 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-77 : ℚ) * A + C (73 : ℚ) * (X * dA) + C (-21 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (16 : ℚ) * A + C (50 : ℚ) * (X * dA) + C (-56 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-24 : ℚ) * (X * dA) + C (-28 : ℚ) * (X * (X * d2A))) = C (-22 : ℚ) * X ^ 1 + C (-64 : ℚ) * X ^ 2 := by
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

end OMA.S_oeis_a157418

theorem OMA.solution : type_of% @OMA.S_oeis_a157418.main :=
  OMA.S_oeis_a157418.main_proof
