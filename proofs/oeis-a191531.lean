import OMAStatements.S_oeis_a191531
import Mathlib

/-!
Proof. S ^ 2 = R and (den) G = (num). Clearing the square root gives Q G - P = B S with polynomials
P, B, Q; differentiating and eliminating S and S' yields a first-order linear differential
equation p1 G' + p0 G = q. A polynomial combination of it and its derivatives equals the
operator of the recurrence applied to G (after cancelling a polynomial factor with nonzero
constant term), and comparing coefficients gives the recurrence.
-/

open OMA.S_oeis_a191531 PowerSeries

namespace Aux_a191531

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

set_option maxHeartbeats 2000000 in
lemma key (G : ℚ⟦X⟧) (hG : ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧) * G = X*(3-2*X-S)) :
    -8 * (X ^ 4 * G) - 2 * (X ^ 3 * G) - 2 * (X ^ 2 * G) + 6 * (X * G) - 16 * (X ^ 4 * (X * derivative ℚ G)) + 14 * (X ^ 3 * (X * derivative ℚ G)) + 6 * (X ^ 2 * (X * derivative ℚ G)) - 2 * (X * (X * derivative ℚ G)) - 2 * (X * derivative ℚ G) - 4 * (X ^ 4 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 8 * (X ^ 3 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 3 * (X ^ 2 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 2 * (X * (X ^ 2 * derivative ℚ (derivative ℚ G))) + (X ^ 2 * derivative ℚ (derivative ℚ G)) = (-2 * X) := by
  have hS : S ^ 2 = (1 - 4 * X ^ 2) := by rw [S_sq, R]
  have hE : (-4 * X + 24 * X ^ 2 - 56 * X ^ 3 + 64 * X ^ 4 - 36 * X ^ 5 + 8 * X ^ 6) * G - (4 * X - 16 * X ^ 2 + 20 * X ^ 3 - 8 * X ^ 4) - (-4 * X + 12 * X ^ 2 - 12 * X ^ 3 + 4 * X ^ 4) * S = 0 := by
    linear_combination ((1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) - (1 - 2 * X + X ^ 2) * S) * hG + (G*X^4 - 4*G*X^3 + 6*G*X^2 - 4*G*X + G + X^3 - 2*X^2 + X) * hS
  have h1 : 2 * S * derivative ℚ S = (-8 * X) := by
    have h := congrArg (derivative ℚ) hS
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hE1 : (-4 + 48 * X - 168 * X ^ 2 + 256 * X ^ 3 - 180 * X ^ 4 + 48 * X ^ 5) * G + (-4 * X + 24 * X ^ 2 - 56 * X ^ 3 + 64 * X ^ 4 - 36 * X ^ 5 + 8 * X ^ 6) * derivative ℚ G - (4 - 32 * X + 60 * X ^ 2 - 32 * X ^ 3) - (-4 + 24 * X - 36 * X ^ 2 + 16 * X ^ 3) * S - (-4 * X + 12 * X ^ 2 - 12 * X ^ 3 + 4 * X ^ 4) * derivative ℚ S = 0 := by
    have h := congrArg (derivative ℚ) hE
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hT0 : (32 * X ^ 2 - 288 * X ^ 3 + 992 * X ^ 4 - 1312 * X ^ 5 - 1120 * X ^ 6 + 6944 * X ^ 7 - 11872 * X ^ 8 + 11168 * X ^ 9 - 6208 * X ^ 10 + 1920 * X ^ 11 - 256 * X ^ 12) * derivative ℚ G + (-96 * X ^ 2 + 832 * X ^ 3 - 2976 * X ^ 4 + 5504 * X ^ 5 - 5024 * X ^ 6 + 576 * X ^ 7 + 3488 * X ^ 8 - 3584 * X ^ 9 + 1536 * X ^ 10 - 256 * X ^ 11) * G = (32 * X ^ 2 - 256 * X ^ 3 + 960 * X ^ 4 - 2176 * X ^ 5 + 3104 * X ^ 6 - 2688 * X ^ 7 + 1280 * X ^ 8 - 256 * X ^ 9) := by
    linear_combination (2 * (1 - 4 * X ^ 2) * (-4 * X + 12 * X ^ 2 - 12 * X ^ 3 + 4 * X ^ 4)) * hE1 - (2 * (1 - 4 * X ^ 2) * (-4 + 24 * X - 36 * X ^ 2 + 16 * X ^ 3) + (-8 * X) * (-4 * X + 12 * X ^ 2 - 12 * X ^ 3 + 4 * X ^ 4)) * hE - (2 * (-4 * X + 12 * X ^ 2 - 12 * X ^ 3 + 4 * X ^ 4) ^ 2 * derivative ℚ S) * hS + ((-4 * X + 12 * X ^ 2 - 12 * X ^ 3 + 4 * X ^ 4) ^ 2 * S) * h1
  have hT1 : (32 * X ^ 2 - 288 * X ^ 3 + 992 * X ^ 4 - 1312 * X ^ 5 - 1120 * X ^ 6 + 6944 * X ^ 7 - 11872 * X ^ 8 + 11168 * X ^ 9 - 6208 * X ^ 10 + 1920 * X ^ 11 - 256 * X ^ 12) * derivative ℚ (derivative ℚ G) + (-96 * X ^ 2 + 832 * X ^ 3 - 2976 * X ^ 4 + 5504 * X ^ 5 - 5024 * X ^ 6 + 576 * X ^ 7 + 3488 * X ^ 8 - 3584 * X ^ 9 + 1536 * X ^ 10 - 256 * X ^ 11) * derivative ℚ G + (64 * X - 864 * X ^ 2 + 3968 * X ^ 3 - 6560 * X ^ 4 - 6720 * X ^ 5 + 48608 * X ^ 6 - 94976 * X ^ 7 + 100512 * X ^ 8 - 62080 * X ^ 9 + 21120 * X ^ 10 - 3072 * X ^ 11) * derivative ℚ G + (-192 * X + 2496 * X ^ 2 - 11904 * X ^ 3 + 27520 * X ^ 4 - 30144 * X ^ 5 + 4032 * X ^ 6 + 27904 * X ^ 7 - 32256 * X ^ 8 + 15360 * X ^ 9 - 2816 * X ^ 10) * G = (64 * X - 768 * X ^ 2 + 3840 * X ^ 3 - 10880 * X ^ 4 + 18624 * X ^ 5 - 18816 * X ^ 6 + 10240 * X ^ 7 - 2304 * X ^ 8) := by
    have h := congrArg (derivative ℚ) hT0
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  refine mul_left_cancel₀ (a := (32 * X - 320 * X ^ 2 + 1376 * X ^ 3 - 3328 * X ^ 4 + 4960 * X ^ 5 - 4672 * X ^ 6 + 2720 * X ^ 7 - 896 * X ^ 8 + 128 * X ^ 9)) (fun z => by simpa [lit, coeff_X_pow, coeff_X, coeff_one, mul_comm] using congrArg (coeff 1) z) ?_
  linear_combination ((-4 + 18 * X - 18 * X ^ 2)) * hT0 + ((X - 3 * X ^ 2 + 2 * X ^ 3)) * hT1

lemma a_eq (k : ℕ) : a k = coeff k ((X*(3-2*X-S)) * ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧)⁻¹) := by
  unfold a
  congr 1
  have hS : S ^ 2 = 1 - 4 * X ^ 2 := by rw [S_sq, R]
  have hA : (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧) * (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [lit])
  have hA' : ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧) * ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [lit, S_zero])
  have hX : (-1 + 2 * X + (1 - X) * S) * ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧) = (X*(3-2*X-S)) * (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3) := by
    linear_combination (1 - X) ^ 3 * hS
  generalize (1 - 4 * X + 5 * X ^ 2 - 2 * X ^ 3 : ℚ⟦X⟧)⁻¹ = A at hA ⊢
  generalize ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧)⁻¹ = A' at hA' ⊢
  linear_combination (-((-1 + 2 * X + (1 - X) * S) * A)) * hA' + ((X*(3-2*X-S)) * A') * hA + (A * A') * hX

end Aux_a191531

theorem OMA.solution : type_of% @OMA.S_oeis_a191531.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have hG : ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧) * ((X*(3-2*X-S)) * ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧)⁻¹) = X*(3-2*X-S) := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Aux_a191531.lit, Aux_a191531.S_zero]), mul_one]
  have h := congrArg (coeff (m + 4)) (Aux_a191531.key _ hG)
  simp only [Aux_a191531.a_eq]
  rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega, show m + 4 - 4 = m + 0 by omega]
  generalize (X*(3-2*X-S)) * ((1-X) ^ 2*(1-2*X+S) : ℚ⟦X⟧)⁻¹ = G at h ⊢
  generalize hG2 : X ^ 2 * derivative ℚ (derivative ℚ G) = G2 at h
  have e2 : ∀ i, coeff i G2 = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := fun i => by rw [← hG2]; exact Aux_a191531.t2 G i
  generalize hG1 : X * derivative ℚ G = G1 at h
  have e1 : ∀ i, coeff i G1 = (i : ℚ) * coeff i G := fun i => by rw [← hG1]; exact Aux_a191531.t1 G i
  simp [Aux_a191531.lit, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one] at h
  simp only [e1, e2] at h
  push_cast at h ⊢
  linear_combination h
