import OMAStatements.S_oeis_a188460

/-!
Proof of the conjectured recurrence for OEIS A188460.

With S the square root of R (S^2 = R, constant term 1), the generating function A satisfies
A * D = P + Q * S. Differentiating this relation and S^2 = R and eliminating S and its
derivatives shows that A satisfies a linear differential equation with polynomial
coefficients, L(A) = T with T a polynomial of low degree. Comparing coefficients of
L(A) = T gives the recurrence.
-/

namespace OMA.S_oeis_a188460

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
    ((n : ℚ) ^ 2 + 6 * (n : ℚ) + 5) * a n + (-2 * (n : ℚ) ^ 2 - 9 * (n : ℚ) - 10) * a (n - 1)
      + (-(n : ℚ) ^ 2 - 3 * (n : ℚ) - 2) * a (n - 2)
      + (-2 * (n : ℚ) ^ 2 - 3 * (n : ℚ) - 1) * a (n - 3) + ((n : ℚ) ^ 2 - 4) * a (n - 4) = 0 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  simp only [a]
  set D : ℚ⟦X⟧ := 2 with hDdef
  set A : ℚ⟦X⟧ := (1 - 2 * X - X ^ 3 + (-1 + X) * S) * D⁻¹ with hAdef
  have hR : constantCoeff R = 1 := by simp [R]
  have hRd : R = 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4 := rfl
  have hS0 : S * S = R := by rw [← pow_two]; exact sqS R hR
  have hDc : constantCoeff D ≠ 0 := by simp [hDdef, ccnum]
  have hA0 : A * D = 1 - 2 * X - X ^ 3 + (-1 + X) * S := by
    rw [hAdef, mul_assoc, PowerSeries.inv_mul_cancel _ hDc, mul_one]
  have hSne : S ≠ 0 := by
    intro h; rw [h, zero_mul] at hS0; rw [← hS0] at hR; simp at hR
  have hDne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  set dA := (PowerSeries.derivative ℚ) A with hdA
  set dS := (PowerSeries.derivative ℚ) S with hdS
  set d2A := (PowerSeries.derivative ℚ) dA with hd2A
  set d2S := (PowerSeries.derivative ℚ) dS with hd2S
  have hA0' : (2 * A) = (-X ^ 3 + X * S - 2 * X - S + 1) := by rw [hDdef] at hA0; linear_combination hA0
  have hS0' : (S ^ 2) = (X ^ 4 - 2 * X ^ 3 - X ^ 2 - 2 * X + 1) := by rw [hRd] at hS0; linear_combination hS0
  have hA1' : (2 * dA) = (-3 * X ^ 2 + X * dS + S - dS - 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hS1' : (2 * S * dS) = (4 * X ^ 3 - 6 * X ^ 2 - 2 * X - 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS0'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS] at h
    linear_combination h
  have hA2' : (2 * d2A) = (X * d2S - 6 * X + 2 * dS - d2S) := by
    have h := congrArg (PowerSeries.derivative ℚ) hA1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have hS2' : (2 * S * d2S) = (12 * X ^ 2 - 12 * X - 2 * dS ^ 2 - 2) := by
    have h := congrArg (PowerSeries.derivative ℚ) hS1'
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub, map_neg, Derivation.map_one_eq_zero, dnum, nsmul_eq_mul, pow_one, pow_zero,
      PowerSeries.derivative_X, smul_eq_mul, map_zero, ← hdA, ← hdS, ← hd2A, ← hd2S] at h
    linear_combination h
  have key : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 * ((X ^ 6 * d2A - X ^ 5 * dA - 2 * X ^ 5 * d2A - 3 * X ^ 4 * A + 3 * X ^ 4 * dA - X ^ 4 * d2A - 3 * X ^ 3 * A + 2 * X ^ 3 * dA - 2 * X ^ 3 * d2A - 2 * X ^ 2 * A + 5 * X ^ 2 * dA + X ^ 2 * d2A - 6 * X * A - 3 * X * dA) - (3 * X ^ 6 + 5 * X ^ 5)) = 0 := by
    rw [hDdef]
    linear_combination (32 * X ^ 6 * S ^ 3 - 64 * X ^ 5 * S ^ 3 - 32 * X ^ 4 * S ^ 3 - 64 * X ^ 3 * S ^ 3 + 32 * X ^ 2 * S ^ 3) * hA2' + (-32 * X ^ 5 * S ^ 3 + 96 * X ^ 4 * S ^ 3 + 64 * X ^ 3 * S ^ 3 + 160 * X ^ 2 * S ^ 3 - 96 * X * S ^ 3) * hA1' + (-96 * X ^ 4 * S ^ 3 - 96 * X ^ 3 * S ^ 3 - 64 * X ^ 2 * S ^ 3 - 192 * X * S ^ 3) * hA0' + (16 * X ^ 7 * S ^ 2 - 48 * X ^ 6 * S ^ 2 + 16 * X ^ 5 * S ^ 2 - 16 * X ^ 4 * S ^ 2 + 48 * X ^ 3 * S ^ 2 - 16 * X ^ 2 * S ^ 2) * hS2' + (-32 * X ^ 10 + 144 * X ^ 9 - 160 * X ^ 8 - 16 * X ^ 7 * S * dS + 48 * X ^ 7 + 16 * X ^ 6 * S ^ 2 + 48 * X ^ 6 * S * dS - 176 * X ^ 6 - 16 * X ^ 5 * S * dS + 176 * X ^ 5 - 48 * X ^ 4 * S ^ 2 + 16 * X ^ 4 * S * dS - 16 * X ^ 4 - 16 * X ^ 3 * S ^ 2 - 48 * X ^ 3 * S * dS + 32 * X ^ 3 - 96 * X ^ 2 * S ^ 2 + 16 * X ^ 2 * S * dS - 16 * X ^ 2 + 48 * X * S ^ 2) * hS1' + (128 * X ^ 9 - 512 * X ^ 8 + 544 * X ^ 7 - 96 * X ^ 6 - 128 * X ^ 5 * S ^ 2 + 160 * X ^ 5 + 96 * X ^ 4 * S ^ 2 - 160 * X ^ 4 + 96 * X ^ 3 * S ^ 2 - 32 * X ^ 3 + 32 * X ^ 2 * S ^ 2 - 32 * X ^ 2 + 96 * X * S ^ 2) * hS0'
  have hL : (C (-3 : ℚ) * (X * dA) + C (1 : ℚ) * (X * (X * d2A))) + X ^ 1 * (C (-6 : ℚ) * A + C (5 : ℚ) * (X * dA) + C (-2 : ℚ) * (X * (X * d2A))) + X ^ 2 * (C (-2 : ℚ) * A + C (2 : ℚ) * (X * dA) + C (-1 : ℚ) * (X * (X * d2A))) + X ^ 3 * (C (-3 : ℚ) * A + C (3 : ℚ) * (X * dA) + C (-2 : ℚ) * (X * (X * d2A))) + X ^ 4 * (C (-3 : ℚ) * A + C (-1 : ℚ) * (X * dA) + C (1 : ℚ) * (X * (X * d2A))) = C (5 : ℚ) * X ^ 5 + C (3 : ℚ) * X ^ 6 := by
    have hm : (2 ^ 3 : ℚ⟦X⟧) * D ^ 3 * S ^ 3 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero ((pow_ne_zero _ two_ne)) (pow_ne_zero _ hDne)) (pow_ne_zero _ hSne)
    have := (mul_eq_zero.1 key).resolve_left hm
    simp only [map_neg, map_natCast, map_ofNat, map_one, map_zero, map_intCast, Nat.cast_ofNat] at this ⊢
    linear_combination this
  have e := congrArg (coeff (m + 9)) hL
  simp only [map_add, map_sub, map_neg, neg_mul, coeff_C_mul, coeff_X_pow_mul', le_aux, if_true,
    hdA, hd2A, cX1, cX2, coeff_X_pow, mul_ite, mul_one, mul_zero, if_false] at e
  try simp only [Nat.add_sub_cancel] at e ⊢
  push_cast at e ⊢
  linear_combination e

end OMA.S_oeis_a188460

theorem OMA.solution : type_of% @OMA.S_oeis_a188460.main :=
  OMA.S_oeis_a188460.main_proof
