import OMAStatements.S_oeis_a128746
import Mathlib

/-!
Proof. S ^ 2 = R and (den) G = (num). Clearing the square root gives Q G - P = B S with polynomials
P, B, Q; differentiating and eliminating S and S' yields a first-order linear differential
equation p1 G' + p0 G = q. A polynomial combination of it and its derivatives equals the
operator of the recurrence applied to G (after cancelling a polynomial factor with nonzero
constant term), and comparing coefficients gives the recurrence.
-/

open OMA.S_oeis_a128746 PowerSeries

namespace Aux_a128746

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

lemma key (G : ℚ⟦X⟧) (hG : ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧) * G = 2 * X * (1 + X + S)) :
    5 * (X * G) + 2 * G - 15 * (X ^ 2 * (X * derivative ℚ G)) + 15 * (X * (X * derivative ℚ G)) - 2 * (X * derivative ℚ G) - 5 * (X ^ 2 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 6 * (X * (X ^ 2 * derivative ℚ (derivative ℚ G))) - (X ^ 2 * derivative ℚ (derivative ℚ G)) = 0 := by
  have hS : S ^ 2 = (1 - 6 * X + 5 * X ^ 2) := by rw [S_sq, R]
  have hE : (16 * X ^ 4) * G - (16 * X ^ 2 - 88 * X ^ 3 + 88 * X ^ 4) - (-16 * X ^ 2 + 40 * X ^ 3) * S = 0 := by
    linear_combination ((2 - 12 * X + 14 * X ^ 2) - (2 - 6 * X) * S) * hG + (-6*G*S*X + 2*G*S + 22*G*X^2 - 12*G*X + 2*G + 12*X^2 - 4*X) * hS
  have h1 : 2 * S * derivative ℚ S = (-6 + 10 * X) := by
    have h := congrArg (derivative ℚ) hS
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hE1 : (64 * X ^ 3) * G + (16 * X ^ 4) * derivative ℚ G - (32 * X - 264 * X ^ 2 + 352 * X ^ 3) - (-32 * X + 120 * X ^ 2) * S - (-16 * X ^ 2 + 40 * X ^ 3) * derivative ℚ S = 0 := by
    have h := congrArg (derivative ℚ) hE
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hT0 : (-512 * X ^ 6 + 4352 * X ^ 7 - 10240 * X ^ 8 + 6400 * X ^ 9) * derivative ℚ G + (-1024 * X ^ 5 + 5888 * X ^ 6 - 6400 * X ^ 7) * G = (-1536 * X ^ 6) := by
    linear_combination (2 * (1 - 6 * X + 5 * X ^ 2) * (-16 * X ^ 2 + 40 * X ^ 3)) * hE1 - (2 * (1 - 6 * X + 5 * X ^ 2) * (-32 * X + 120 * X ^ 2) + (-6 + 10 * X) * (-16 * X ^ 2 + 40 * X ^ 3)) * hE - (2 * (-16 * X ^ 2 + 40 * X ^ 3) ^ 2 * derivative ℚ S) * hS + ((-16 * X ^ 2 + 40 * X ^ 3) ^ 2 * S) * h1
  have hT1 : (-512 * X ^ 6 + 4352 * X ^ 7 - 10240 * X ^ 8 + 6400 * X ^ 9) * derivative ℚ (derivative ℚ G) + (-1024 * X ^ 5 + 5888 * X ^ 6 - 6400 * X ^ 7) * derivative ℚ G + (-3072 * X ^ 5 + 30464 * X ^ 6 - 81920 * X ^ 7 + 57600 * X ^ 8) * derivative ℚ G + (-5120 * X ^ 4 + 35328 * X ^ 5 - 44800 * X ^ 6) * G = (-9216 * X ^ 5) := by
    have h := congrArg (derivative ℚ) hT0
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  refine mul_left_cancel₀ (a := (-512 * X ^ 5 + 1280 * X ^ 6)) (fun z => by simpa [lit, coeff_X_pow, coeff_X, coeff_one, mul_comm] using congrArg (coeff 5) z) ?_
  linear_combination ((6)) * hT0 + ((-X)) * hT1

lemma norm_eq (G : ℚ⟦X⟧) (hG : ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧) * G = 2 * X * (1 + X + S)) :
    (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) * (2 : ℚ⟦X⟧)⁻¹ = X ^ 2 * G := by
  have hS : S ^ 2 = (1 - 6 * X + 5 * X ^ 2) := by rw [S_sq, R]
  have hE : (16 * X ^ 4) * G - (16 * X ^ 2 - 88 * X ^ 3 + 88 * X ^ 4) - (-16 * X ^ 2 + 40 * X ^ 3) * S = 0 := by
    linear_combination ((2 - 12 * X + 14 * X ^ 2) - (2 - 6 * X) * S) * hG + (-6*G*S*X + 2*G*S + 22*G*X^2 - 12*G*X + 2*G + 12*X^2 - 4*X) * hS
  have h2 : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [lit])
  have hX : (8 * X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro z
    have := congrArg (coeff 2) z
    simp [lit, coeff_X_pow] at this
  have hc : (8 * X ^ 2 : ℚ⟦X⟧) * (2 - 11 * X + 11 * X ^ 2 + (-2 + 5 * X) * S) = (8 * X ^ 2 : ℚ⟦X⟧) * (X ^ 2 * G * 2) := by
    linear_combination (-1 : ℚ⟦X⟧) * hE
  have hc' := mul_left_cancel₀ hX hc
  rw [hc', mul_assoc, h2, mul_one]

lemma a_eq (k : ℕ) : a k = coeff k ((2 * X * (1 + X + S)) * ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧)⁻¹) := by
  have hG : ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧) * ((2 * X * (1 + X + S)) * ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧)⁻¹) = 2 * X * (1 + X + S) := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [lit, S_zero]), mul_one]
  rw [a, norm_eq _ hG, coeff_X_pow_mul']
  simp

end Aux_a128746

theorem OMA.solution : type_of% @OMA.S_oeis_a128746.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hG : ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧) * ((2 * X * (1 + X + S)) * ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧)⁻¹) = 2 * X * (1 + X + S) := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Aux_a128746.lit, Aux_a128746.S_zero]), mul_one]
  have h := congrArg (coeff (m + 3)) (Aux_a128746.key _ hG)
  simp only [Aux_a128746.a_eq]
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  generalize (2 * X * (1 + X + S)) * ((1 - 3 * X + S) ^ 2 : ℚ⟦X⟧)⁻¹ = G at h ⊢
  generalize hG2 : X ^ 2 * derivative ℚ (derivative ℚ G) = G2 at h
  have e2 : ∀ i, coeff i G2 = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := fun i => by rw [← hG2]; exact Aux_a128746.t2 G i
  generalize hG1 : X * derivative ℚ G = G1 at h
  have e1 : ∀ i, coeff i G1 = (i : ℚ) * coeff i G := fun i => by rw [← hG1]; exact Aux_a128746.t1 G i
  simp [Aux_a128746.lit, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one] at h
  simp only [e1, e2] at h
  push_cast at h ⊢
  linear_combination h
