import OMAStatements.S_oeis_a126322
import Mathlib

/-!
Proof. S ^ 2 = R and (den) G = (num). Clearing the square root gives Q G - P = B S with polynomials
P, B, Q; differentiating and eliminating S and S' yields a first-order linear differential
equation p1 G' + p0 G = q. A polynomial combination of it and its derivatives equals the
operator of the recurrence applied to G (after cancelling a polynomial factor with nonzero
constant term), and comparing coefficients gives the recurrence.
-/

open OMA.S_oeis_a126322 PowerSeries

namespace Aux_a126322

lemma lit (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm

lemma S_sq : S ^ 2 = R := by
  have hb : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom hs, ← map_pow, hb, map_add, map_one, substAlgHom_X]
  ring

lemma S_zero : constantCoeff S = 1 := by
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hc
  have h1 : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) - 1) = 0 := by
    simp [PowerSeries.binomialSeries_constantCoeff]
  have h2 := PowerSeries.constantCoeff_subst_eq_zero (S := ℚ) (a := R - 1) hc _ h1
  have h3 : subst (R - 1) ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) - 1) = S - 1 := by
    rw [← coe_substAlgHom hs, map_sub, map_one, coe_substAlgHom]; rfl
  rw [h3] at h2
  have h4 : constantCoeff (S - 1) = 0 := h2
  rwa [map_sub, map_one, sub_eq_zero] at h4

lemma t1 (G : ℚ⟦X⟧) (i : ℕ) : coeff i (X * derivative ℚ G) = (i : ℚ) * coeff i G := by
  cases i with
  | zero => simp
  | succ i => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma t2 (G : ℚ⟦X⟧) (i : ℕ) :
    coeff i (X ^ 2 * derivative ℚ (derivative ℚ G)) = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := by
  rcases i with _ | _ | i
  · simp
  · simp [pow_two, mul_assoc, coeff_succ_X_mul]
  · rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative]
    push_cast; ring

lemma t3 (G : ℚ⟦X⟧) (i : ℕ) :
    coeff i (X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G))) =
      (i : ℚ) * ((i : ℚ) - 1) * ((i : ℚ) - 2) * coeff i G := by
  rcases i with _ | _ | _ | i
  · simp
  · simp [pow_succ, mul_assoc, coeff_succ_X_mul]
  · simp [pow_succ, mul_assoc, coeff_succ_X_mul]
  · rw [pow_succ, pow_two, mul_assoc, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_derivative, coeff_derivative, coeff_derivative]
    push_cast; ring

set_option maxHeartbeats 2000000 in
lemma key (G : ℚ⟦X⟧) (hG : (18 : ℚ⟦X⟧) * G = 1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 + (-1 + 3 * X - 9 * X ^ 2) * S) :
    200448 * (X ^ 4 * G) + 29484 * (X ^ 3 * G) - 25272 * (X ^ 2 * G) + 4032 * (X * G) - 17172 * (X ^ 4 * (X * derivative ℚ G)) + 3078 * (X ^ 2 * (X * derivative ℚ G)) - 3582 * (X * (X * derivative ℚ G)) + 672 * (X * derivative ℚ G) - 9180 * (X ^ 4 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 1620 * (X ^ 2 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 855 * (X * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 105 * (X ^ 2 * derivative ℚ (derivative ℚ G)) - 900 * (X ^ 4 * (X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)))) + 225 * (X ^ 2 * (X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)))) - 150 * (X * (X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)))) + 25 * (X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G))) = (4548 * X ^ 4 - 24156 * X ^ 5 + 103518 * X ^ 6 - 132678 * X ^ 7) := by
  have hS : S ^ 2 = (1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4) := by rw [S_sq, R]
  have hE : (324) * G - (18 - 108 * X + 324 * X ^ 2 - 486 * X ^ 3) - (-18 + 54 * X - 162 * X ^ 2) * S = 0 := by
    linear_combination ((18) - 0 * S) * hG + (0) * hS
  have h1 : 2 * S * derivative ℚ S = (-6 + 18 * X - 144 * X ^ 3) := by
    have h := congrArg (derivative ℚ) hS
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hE1 : 0 * G + (324) * derivative ℚ G - (-108 + 648 * X - 1458 * X ^ 2) - (54 - 324 * X) * S - (-18 + 54 * X - 162 * X ^ 2) * derivative ℚ S = 0 := by
    have h := congrArg (derivative ℚ) hE
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hT0 : (-11664 + 104976 * X - 419904 * X ^ 2 + 944784 * X ^ 3 - 524880 * X ^ 4 - 1259712 * X ^ 5 + 3779136 * X ^ 6) * derivative ℚ G + (-69984 + 629856 * X - 2204496 * X ^ 2 + 1994544 * X ^ 3 + 3779136 * X ^ 4 - 15116544 * X ^ 5) * G = (-46656 * X ^ 3 + 349920 * X ^ 4 - 1679616 * X ^ 5 + 4408992 * X ^ 6 - 7558272 * X ^ 7 + 5668704 * X ^ 8) := by
    linear_combination (2 * (1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4) * (-18 + 54 * X - 162 * X ^ 2)) * hE1 - (2 * (1 - 6 * X + 9 * X ^ 2 - 36 * X ^ 4) * (54 - 324 * X) + (-6 + 18 * X - 144 * X ^ 3) * (-18 + 54 * X - 162 * X ^ 2)) * hE - (2 * (-18 + 54 * X - 162 * X ^ 2) ^ 2 * derivative ℚ S) * hS + ((-18 + 54 * X - 162 * X ^ 2) ^ 2 * S) * h1
  have hT1 : (-11664 + 104976 * X - 419904 * X ^ 2 + 944784 * X ^ 3 - 524880 * X ^ 4 - 1259712 * X ^ 5 + 3779136 * X ^ 6) * derivative ℚ (derivative ℚ G) + (-69984 + 629856 * X - 2204496 * X ^ 2 + 1994544 * X ^ 3 + 3779136 * X ^ 4 - 15116544 * X ^ 5) * derivative ℚ G + (104976 - 839808 * X + 2834352 * X ^ 2 - 2099520 * X ^ 3 - 6298560 * X ^ 4 + 22674816 * X ^ 5) * derivative ℚ G + (629856 - 4408992 * X + 5983632 * X ^ 2 + 15116544 * X ^ 3 - 75582720 * X ^ 4) * G = (-139968 * X ^ 2 + 1399680 * X ^ 3 - 8398080 * X ^ 4 + 26453952 * X ^ 5 - 52907904 * X ^ 6 + 45349632 * X ^ 7) := by
    have h := congrArg (derivative ℚ) hT0
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hT2 : (-11664 + 104976 * X - 419904 * X ^ 2 + 944784 * X ^ 3 - 524880 * X ^ 4 - 1259712 * X ^ 5 + 3779136 * X ^ 6) * derivative ℚ (derivative ℚ (derivative ℚ G)) + (-69984 + 629856 * X - 2204496 * X ^ 2 + 1994544 * X ^ 3 + 3779136 * X ^ 4 - 15116544 * X ^ 5) * derivative ℚ (derivative ℚ G) + (209952 - 1679616 * X + 5668704 * X ^ 2 - 4199040 * X ^ 3 - 12597120 * X ^ 4 + 45349632 * X ^ 5) * derivative ℚ (derivative ℚ G) + (1259712 - 8817984 * X + 11967264 * X ^ 2 + 30233088 * X ^ 3 - 151165440 * X ^ 4) * derivative ℚ G + (-839808 + 5668704 * X - 6298560 * X ^ 2 - 25194240 * X ^ 3 + 113374080 * X ^ 4) * derivative ℚ G + (-4408992 + 11967264 * X + 45349632 * X ^ 2 - 302330880 * X ^ 3) * G = (-279936 * X + 4199040 * X ^ 2 - 33592320 * X ^ 3 + 132269760 * X ^ 4 - 317447424 * X ^ 5 + 317447424 * X ^ 6) := by
    have h := congrArg (derivative ℚ) hT1
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  refine mul_left_cancel₀ (a := (11664 - 69984 * X + 314928 * X ^ 2 - 629856 * X ^ 3 + 944784 * X ^ 4)) (fun z => by simpa [lit] using congrArg constantCoeff z) ?_
  linear_combination ((-672 * X + 1251 * X ^ 2 - 5553 * X ^ 3)) * hT0 + ((-105 * X ^ 2 + 240 * X ^ 3 - 495 * X ^ 4)) * hT1 + ((-25 * X ^ 3 + 75 * X ^ 4 - 225 * X ^ 5)) * hT2

end Aux_a126322

theorem OMA.solution : type_of% @OMA.S_oeis_a126322.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hG : (18 : ℚ⟦X⟧) * ((1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 + (-1 + 3 * X - 9 * X ^ 2) * S) * (18 : ℚ⟦X⟧)⁻¹) = 1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 + (-1 + 3 * X - 9 * X ^ 2) * S := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Aux_a126322.lit, Aux_a126322.S_zero]), mul_one]
  have h := congrArg (coeff (m + 8)) (Aux_a126322.key _ hG)
  simp only [a]
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m by omega]
  generalize (1 - 6 * X + 18 * X ^ 2 - 27 * X ^ 3 + (-1 + 3 * X - 9 * X ^ 2) * S) * (18 : ℚ⟦X⟧)⁻¹ = G at h ⊢
  generalize hG3 : X ^ 3 * derivative ℚ (derivative ℚ (derivative ℚ G)) = G3 at h
  have e3 : ∀ i, coeff i G3 = (i : ℚ) * ((i : ℚ) - 1) * ((i : ℚ) - 2) * coeff i G := fun i => by rw [← hG3]; exact Aux_a126322.t3 G i
  generalize hG2 : X ^ 2 * derivative ℚ (derivative ℚ G) = G2 at h
  have e2 : ∀ i, coeff i G2 = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := fun i => by rw [← hG2]; exact Aux_a126322.t2 G i
  generalize hG1 : X * derivative ℚ G = G1 at h
  have e1 : ∀ i, coeff i G1 = (i : ℚ) * coeff i G := fun i => by rw [← hG1]; exact Aux_a126322.t1 G i
  simp [Aux_a126322.lit, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one] at h
  simp only [e1, e2, e3] at h
  push_cast at h ⊢
  linear_combination h
