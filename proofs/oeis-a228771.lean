import OMAStatements.S_oeis_a228771
import Mathlib

/-!
Proof. S ^ 2 = R and (den) G = (num). Clearing the square root gives Q G - P = B S with polynomials
P, B, Q; differentiating and eliminating S and S' yields a first-order linear differential
equation p1 G' + p0 G = q. A polynomial combination of it and its derivatives equals the
operator of the recurrence applied to G (after cancelling a polynomial factor with nonzero
constant term), and comparing coefficients gives the recurrence.
-/

open OMA.S_oeis_a228771 PowerSeries

namespace Aux_a228771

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
lemma key (G : ℚ⟦X⟧) (hG : (2 - 10 * X + 8 * X ^ 2 : ℚ⟦X⟧) * G = -1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S) :
    2220360 * (X ^ 5 * G) - 4991220 * (X ^ 4 * G) + 5610000 * (X ^ 3 * G) - 2215470 * (X ^ 2 * G) + 271884 * (X * G) - 184152 * (X ^ 5 * (X * derivative ℚ G)) + 1447410 * (X ^ 4 * (X * derivative ℚ G)) - 3639099 * (X ^ 3 * (X * derivative ℚ G)) + 2633745 * (X ^ 2 * (X * derivative ℚ G)) - 724773 * (X * (X * derivative ℚ G)) + 67971 * (X * derivative ℚ G) - 469328 * (X ^ 5 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 808312 * (X ^ 4 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 410045 * (X ^ 3 * (X ^ 2 * derivative ℚ (derivative ℚ G))) + 72365 * (X ^ 2 * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 652 * (X * (X ^ 2 * derivative ℚ (derivative ℚ G))) - 652 * (X ^ 2 * derivative ℚ (derivative ℚ G)) = (200001 * X ^ 3 - 1642287 * X ^ 4 + 4465368 * X ^ 5 - 4015548 * X ^ 6 + 2145732 * X ^ 7 - 1148064 * X ^ 8) := by
  have hS : S ^ 2 = (1 - 4 * X) := by rw [S_sq, R]
  have hE : (4 - 40 * X + 132 * X ^ 2 - 160 * X ^ 3 + 64 * X ^ 4) * G - (-2 + 28 * X - 152 * X ^ 2 + 412 * X ^ 3 - 622 * X ^ 4 + 576 * X ^ 5 - 304 * X ^ 6 + 64 * X ^ 7) - (2 - 24 * X + 108 * X ^ 2 - 232 * X ^ 3 + 262 * X ^ 4 - 164 * X ^ 5 + 48 * X ^ 6) * S = 0 := by
    linear_combination ((2 - 10 * X + 8 * X ^ 2) - 0 * S) * hG + (0) * hS
  have h1 : 2 * S * derivative ℚ S = (-4) := by
    have h := congrArg (derivative ℚ) hS
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hE1 : (-40 + 264 * X - 480 * X ^ 2 + 256 * X ^ 3) * G + (4 - 40 * X + 132 * X ^ 2 - 160 * X ^ 3 + 64 * X ^ 4) * derivative ℚ G - (28 - 304 * X + 1236 * X ^ 2 - 2488 * X ^ 3 + 2880 * X ^ 4 - 1824 * X ^ 5 + 448 * X ^ 6) - (-24 + 216 * X - 696 * X ^ 2 + 1048 * X ^ 3 - 820 * X ^ 4 + 288 * X ^ 5) * S - (2 - 24 * X + 108 * X ^ 2 - 232 * X ^ 3 + 262 * X ^ 4 - 164 * X ^ 5 + 48 * X ^ 6) * derivative ℚ S = 0 := by
    have h := congrArg (derivative ℚ) hE
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  have hT0 : (16 - 416 * X + 4720 * X ^ 2 - 30720 * X ^ 3 + 126992 * X ^ 4 - 349568 * X ^ 5 + 655344 * X ^ 6 - 843616 * X ^ 7 + 741376 * X ^ 8 - 431104 * X ^ 9 + 151552 * X ^ 10 - 24576 * X ^ 11) * derivative ℚ G + (64 - 1504 * X + 15264 * X ^ 2 - 87872 * X ^ 3 + 317600 * X ^ 4 - 755424 * X ^ 5 + 1206592 * X ^ 6 - 1289920 * X ^ 7 + 887040 * X ^ 8 - 353280 * X ^ 9 + 61440 * X ^ 10) * G = (48 * X ^ 2 - 1120 * X ^ 3 + 11296 * X ^ 4 - 64416 * X ^ 5 + 228528 * X ^ 6 - 525216 * X ^ 7 + 796032 * X ^ 8 - 803168 * X ^ 9 + 541568 * X ^ 10 - 244992 * X ^ 11 + 73728 * X ^ 12 - 12288 * X ^ 13) := by
    linear_combination (2 * (1 - 4 * X) * (2 - 24 * X + 108 * X ^ 2 - 232 * X ^ 3 + 262 * X ^ 4 - 164 * X ^ 5 + 48 * X ^ 6)) * hE1 - (2 * (1 - 4 * X) * (-24 + 216 * X - 696 * X ^ 2 + 1048 * X ^ 3 - 820 * X ^ 4 + 288 * X ^ 5) + (-4) * (2 - 24 * X + 108 * X ^ 2 - 232 * X ^ 3 + 262 * X ^ 4 - 164 * X ^ 5 + 48 * X ^ 6)) * hE - (2 * (2 - 24 * X + 108 * X ^ 2 - 232 * X ^ 3 + 262 * X ^ 4 - 164 * X ^ 5 + 48 * X ^ 6) ^ 2 * derivative ℚ S) * hS + ((2 - 24 * X + 108 * X ^ 2 - 232 * X ^ 3 + 262 * X ^ 4 - 164 * X ^ 5 + 48 * X ^ 6) ^ 2 * S) * h1
  have hT1 : (16 - 416 * X + 4720 * X ^ 2 - 30720 * X ^ 3 + 126992 * X ^ 4 - 349568 * X ^ 5 + 655344 * X ^ 6 - 843616 * X ^ 7 + 741376 * X ^ 8 - 431104 * X ^ 9 + 151552 * X ^ 10 - 24576 * X ^ 11) * derivative ℚ (derivative ℚ G) + (64 - 1504 * X + 15264 * X ^ 2 - 87872 * X ^ 3 + 317600 * X ^ 4 - 755424 * X ^ 5 + 1206592 * X ^ 6 - 1289920 * X ^ 7 + 887040 * X ^ 8 - 353280 * X ^ 9 + 61440 * X ^ 10) * derivative ℚ G + (-416 + 9440 * X - 92160 * X ^ 2 + 507968 * X ^ 3 - 1747840 * X ^ 4 + 3932064 * X ^ 5 - 5905312 * X ^ 6 + 5931008 * X ^ 7 - 3879936 * X ^ 8 + 1515520 * X ^ 9 - 270336 * X ^ 10) * derivative ℚ G + (-1504 + 30528 * X - 263616 * X ^ 2 + 1270400 * X ^ 3 - 3777120 * X ^ 4 + 7239552 * X ^ 5 - 9029440 * X ^ 6 + 7096320 * X ^ 7 - 3179520 * X ^ 8 + 614400 * X ^ 9) * G = (96 * X - 3360 * X ^ 2 + 45184 * X ^ 3 - 322080 * X ^ 4 + 1371168 * X ^ 5 - 3676512 * X ^ 6 + 6368256 * X ^ 7 - 7228512 * X ^ 8 + 5415680 * X ^ 9 - 2694912 * X ^ 10 + 884736 * X ^ 11 - 159744 * X ^ 12) := by
    have h := congrArg (derivative ℚ) hT0
    simp [lit, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    simp only [map_ofNat] at h
    linear_combination h
  refine mul_left_cancel₀ (a := (16 - 352 * X + 3312 * X ^ 2 - 17472 * X ^ 3 + 57104 * X ^ 4 - 121152 * X ^ 5 + 170736 * X ^ 6 - 160672 * X ^ 7 + 98688 * X ^ 8 - 36352 * X ^ 9 + 6144 * X ^ 10)) (fun z => by simpa [lit] using congrArg constantCoeff z) ?_
  linear_combination ((67971 * X - 467233 * X ^ 2 + 700917 * X ^ 3 + 516663 * X ^ 4 - 951284 * X ^ 5)) * hT0 + ((-652 * X ^ 2 - 3260 * X ^ 3 + 59325 * X ^ 4 - 172745 * X ^ 5 + 117332 * X ^ 6)) * hT1

end Aux_a228771

theorem OMA.solution : type_of% @OMA.S_oeis_a228771.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have hG : (2 - 10 * X + 8 * X ^ 2 : ℚ⟦X⟧) * ((-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S) * (2 - 10 * X + 8 * X ^ 2 : ℚ⟦X⟧)⁻¹) = -1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S := by
    rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [Aux_a228771.lit, Aux_a228771.S_zero]), mul_one]
  have h := congrArg (coeff (m + 9)) (Aux_a228771.key _ hG)
  simp only [a]
  rw [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega, show m + 7 - 3 = m + 4 by omega, show m + 7 - 4 = m + 3 by omega, show m + 7 - 5 = m + 2 by omega]
  generalize (-1 + 9 * X - 27 * X ^ 2 + 35 * X ^ 3 - 28 * X ^ 4 + 8 * X ^ 5 + (1 - 7 * X + 15 * X ^ 2 - 13 * X ^ 3 + 6 * X ^ 4) * S) * (2 - 10 * X + 8 * X ^ 2 : ℚ⟦X⟧)⁻¹ = G at h ⊢
  generalize hG2 : X ^ 2 * derivative ℚ (derivative ℚ G) = G2 at h
  have e2 : ∀ i, coeff i G2 = (i : ℚ) * ((i : ℚ) - 1) * coeff i G := fun i => by rw [← hG2]; exact Aux_a228771.t2 G i
  generalize hG1 : X * derivative ℚ G = G1 at h
  have e1 : ∀ i, coeff i G1 = (i : ℚ) * coeff i G := fun i => by rw [← hG1]; exact Aux_a228771.t1 G i
  simp [Aux_a228771.lit, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one] at h
  simp only [e1, e2] at h
  push_cast at h ⊢
  linear_combination h
