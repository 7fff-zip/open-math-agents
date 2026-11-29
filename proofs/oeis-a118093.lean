import OMAStatements.S_oeis_a118093
import Mathlib

/-!
Proof. S ^ 2 = R and (den) G = (num). Clearing the square root gives Q G - P = B S with polynomials
P, B, Q; differentiating and eliminating S and S' yields a first-order linear differential
equation p1 G' + p0 G = q. A polynomial combination of it and its derivatives equals the
operator of the recurrence applied to G (after cancelling a polynomial factor with nonzero
constant term), and comparing coefficients gives the recurrence.
-/

open OMA.S_oeis_a118093 PowerSeries

namespace Aux_a118093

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
lemma key (G : ℚ⟦X⟧) (hG : (8*(1+X)*(1-8*X) : ℚ⟦X⟧) * G = 1-7*X+4*X ^ 2-(1-3*X)*S) :
    96 * (X ^ 3 * G) + 168 * (X ^ 2 * G) + 672 * (X ^ 3 * (X * derivative ℚ G)) - 36 * (X ^ 2 * (X * derivative ℚ G)) + 90 * (X * (X * derivative ℚ G)) - 12 * (X * derivative ℚ G) + 320 * (X ^ 3 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 240 * (X ^ 2 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 75 * (X * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 5 * (X ^ 2 * derivative ℚ (derivative ℚ G)) = (-6 * X ^ 3) := by
  have hS : S ^ 2 = (1 - 8 * X) := by rw [S_sq, R]
  have hE : (64 - 896 * X + 2112 * X ^ 2 + 7168 * X ^ 3 + 4096 * X ^ 4) * G - (8 - 112 * X + 360 * X ^ 2 + 224 * X ^ 3 - 256 * X ^ 4) - (-8 + 80 * X - 104 * X ^ 2 - 192 * X ^ 3) * S = 0 := by
    linear_combination ((8 - 56 * X - 64 * X ^ 2) - 0 * S) * hG + (0) * hS
  have h1 : 2 * S * derivative ℚ S = (-8) := by
    have h := congrArg (derivative ℚ) hS
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hE1 : (-896 + 4224 * X + 21504 * X ^ 2 + 16384 * X ^ 3) * G + (64 - 896 * X + 2112 * X ^ 2 + 7168 * X ^ 3 + 4096 * X ^ 4) * derivative ℚ G - (-112 + 720 * X + 672 * X ^ 2 - 1024 * X ^ 3) - (80 - 208 * X - 576 * X ^ 2) * S - (-8 + 80 * X - 104 * X ^ 2 - 192 * X ^ 3) * derivative ℚ S = 0 := by
    have h := congrArg (derivative ℚ) hE
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hT0 : (-1024 + 32768 * X - 387072 * X ^ 2 + 1908736 * X ^ 3 - 2094080 * X ^ 4 - 9535488 * X ^ 5 + 9568256 * X ^ 6 + 27262976 * X ^ 7 + 12582912 * X ^ 8) * derivative ℚ G + (24576 * X - 552960 * X ^ 2 + 3833856 * X ^ 3 - 5517312 * X ^ 4 - 18579456 * X ^ 5 - 2359296 * X ^ 6 + 6291456 * X ^ 7) * G = (-3072 * X ^ 2 + 36864 * X ^ 3 - 15360 * X ^ 4 - 546816 * X ^ 5 - 884736 * X ^ 6 - 393216 * X ^ 7) := by
    linear_combination (2 * (1 - 8 * X) * (-8 + 80 * X - 104 * X ^ 2 - 192 * X ^ 3)) * hE1 - (2 * (1 - 8 * X) * (80 - 208 * X - 576 * X ^ 2) + (-8) * (-8 + 80 * X - 104 * X ^ 2 - 192 * X ^ 3)) * hE - (2 * (-8 + 80 * X - 104 * X ^ 2 - 192 * X ^ 3) ^ 2 * derivative ℚ S) * hS + ((-8 + 80 * X - 104 * X ^ 2 - 192 * X ^ 3) ^ 2 * S) * h1
  have hT1 : (-1024 + 32768 * X - 387072 * X ^ 2 + 1908736 * X ^ 3 - 2094080 * X ^ 4 - 9535488 * X ^ 5 + 9568256 * X ^ 6 + 27262976 * X ^ 7 + 12582912 * X ^ 8) * derivative ℚ (derivative ℚ G) + (24576 * X - 552960 * X ^ 2 + 3833856 * X ^ 3 - 5517312 * X ^ 4 - 18579456 * X ^ 5 - 2359296 * X ^ 6 + 6291456 * X ^ 7) * derivative ℚ G + (32768 - 774144 * X + 5726208 * X ^ 2 - 8376320 * X ^ 3 - 47677440 * X ^ 4 + 57409536 * X ^ 5 + 190840832 * X ^ 6 + 100663296 * X ^ 7) * derivative ℚ G + (24576 - 1105920 * X + 11501568 * X ^ 2 - 22069248 * X ^ 3 - 92897280 * X ^ 4 - 14155776 * X ^ 5 + 44040192 * X ^ 6) * G = (-6144 * X + 110592 * X ^ 2 - 61440 * X ^ 3 - 2734080 * X ^ 4 - 5308416 * X ^ 5 - 2752512 * X ^ 6) := by
    have h := congrArg (derivative ℚ) hT0
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  refine mul_left_cancel₀ (a := (1024 - 24576 * X + 190464 * X ^ 2 - 385024 * X ^ 3 - 986112 * X ^ 4 + 1646592 * X ^ 5 + 3604480 * X ^ 6 + 1572864 * X ^ 7)) (fun z => by simpa [lit] using congrArg constantCoeff z) ?_
  linear_combination ((12 * X - 154 * X ^ 2 - 256 * X ^ 3)) * hT0 + ((-5 * X ^ 2 + 35 * X ^ 3 + 40 * X ^ 4)) * hT1

lemma a_eq (k : ℕ) : a k = coeff k ((1-7*X+4*X ^ 2-(1-3*X)*S) * (8*(1+X)*(1-8*X) : ℚ⟦X⟧)⁻¹) := by
  unfold a
  rw [show (8 - 56 * X - 64 * X ^ 2 : ℚ⟦X⟧) = 8*(1+X)*(1-8*X) by ring,
    show (1 - 7 * X + 4 * X ^ 2 + (-1 + 3 * X) * S : ℚ⟦X⟧) = 1-7*X+4*X ^ 2-(1-3*X)*S by ring]

end Aux_a118093

theorem OMA.solution : type_of% @OMA.S_oeis_a118093.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have hG : (8*(1+X)*(1-8*X) : ℚ⟦X⟧) * ((1-7*X+4*X ^ 2-(1-3*X)*S) * (8*(1+X)*(1-8*X) : ℚ⟦X⟧)⁻¹) = 1-7*X+4*X ^ 2-(1-3*X)*S := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Aux_a118093.lit, Aux_a118093.S_zero]), mul_one]
  have h := congrArg (coeff (m + 6)) (Aux_a118093.key _ hG)
  simp only [Aux_a118093.a_eq]
  rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
  generalize (1-7*X+4*X ^ 2-(1-3*X)*S) * (8*(1+X)*(1-8*X) : ℚ⟦X⟧)⁻¹ = G at h ⊢
  generalize hG2 : X ^ 2 * derivative ℚ (derivative ℚ G) = G2 at h
  have e2 : ∀ i, coeff i G2 = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := fun i => by rw [← hG2]; exact Aux_a118093.t2 G i
  generalize hG1 : X * derivative ℚ G = G1 at h
  have e1 : ∀ i, coeff i G1 = (i : ℚ) * coeff i G := fun i => by rw [← hG1]; exact Aux_a118093.t1 G i
  simp [Aux_a118093.lit, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one] at h
  simp only [e1, e2] at h
  push_cast at h ⊢
  linear_combination h
