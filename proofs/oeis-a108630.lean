import OMAStatements.S_oeis_a108630
import Mathlib

open OMA.S_oeis_a108630 PowerSeries

namespace A108630Aux

lemma S_sq : S ^ 2 = R := by
  have hb : (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = 1 + X := by
    rw [sq, ← PowerSeries.binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = ((1 : ℕ) : ℚ) by norm_num,
      PowerSeries.binomialSeries_nat, pow_one]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' (by simp [R])
  rw [S, ← coe_substAlgHom hs, ← map_pow, hb, map_add, map_one, substAlgHom_X]
  ring

lemma S_zero : coeff 0 S = 1 := by
  have hc : constantCoeff (R - 1) = 0 := by simp [R]
  have hs : HasSubst (R - 1) := HasSubst.of_constantCoeff_zero' hc
  have h1 : constantCoeff ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) - 1) = 0 := by
    simp [PowerSeries.binomialSeries_constantCoeff]
  have h2 := PowerSeries.constantCoeff_subst_eq_zero (S := ℚ) (a := R - 1) hc _ h1
  have h3 : subst (R - 1) ((PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) - 1) = S - 1 := by
    rw [← coe_substAlgHom hs, map_sub, map_one, coe_substAlgHom]; rfl
  rw [h3] at h2
  rw [coeff_zero_eq_constantCoeff_apply]
  have h4 : constantCoeff (S - 1) = 0 := h2
  rw [map_sub, map_one, sub_eq_zero] at h4
  exact h4

lemma lit (c : ℕ) [c.AtLeastTwo] : (OfNat.ofNat c : ℚ⟦X⟧) = C (OfNat.ofNat c) := (map_ofNat C c).symm

lemma sq_coeff (k : ℕ) : coeff k (S ^ 2) = ∑ i ∈ Finset.range (k + 1), coeff i S * coeff (k - i) S := by
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i S * coeff j S)]


lemma G_eq : (2 * (1 + X + X ^ 2) : ℚ⟦X⟧) * ((1 + X - S) * (2 * (1 + X + X ^ 2) : ℚ⟦X⟧)⁻¹) = 1 + X - S := by
  rw [mul_comm, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [lit]), mul_one]

end A108630Aux

open A108630Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a108630.main) := by
  intro h
  have h7 := h 7 le_rfl
  simp only [a] at h7
  have e := fun k => (sq_coeff k).symm.trans (congrArg (coeff k) S_sq)
  have f := fun k => congrArg (coeff k) G_eq
  have h0 := S_zero
  have h0c : constantCoeff S = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  generalize hG : (1 + X - S) * (2 * (1 + X + X ^ 2) : ℚ⟦X⟧)⁻¹ = G at f h7
  norm_num at h7
  rw [show (2 * (1 + X + X ^ 2) : ℚ⟦X⟧) * G = C 2 * G + C 2 * (X ^ 1 * G) + C 2 * (X ^ 2 * G) by simp only [lit]; ring] at f
  have e1 := e 1
  simp [Finset.sum_range_succ, R, lit, coeff_X_pow, coeff_one, h0] at e1
  have s1 : coeff 1 S = -1 := by linarith
  have e2 := e 2
  simp [Finset.sum_range_succ, R, lit, coeff_X_pow, coeff_one, h0, s1] at e2
  have s2 : coeff 2 S = -4 := by linarith
  have e3 := e 3
  simp [Finset.sum_range_succ, R, lit, coeff_X_pow, coeff_one, h0, s1, s2] at e3
  have s3 : coeff 3 S = -8 := by linarith
  have e4 := e 4
  simp [Finset.sum_range_succ, R, lit, coeff_X_pow, coeff_one, h0, s1, s2, s3] at e4
  have s4 : coeff 4 S = -18 := by linarith
  have e5 := e 5
  simp [Finset.sum_range_succ, R, lit, coeff_X_pow, coeff_one, h0, s1, s2, s3, s4] at e5
  have s5 : coeff 5 S = -50 := by linarith
  have e6 := e 6
  simp [Finset.sum_range_succ, R, lit, coeff_X_pow, coeff_one, h0, s1, s2, s3, s4, s5] at e6
  have s6 : coeff 6 S = -154 := by linarith
  have e7 := e 7
  simp [Finset.sum_range_succ, R, lit, coeff_X_pow, coeff_one, h0, s1, s2, s3, s4, s5, s6] at e7
  have s7 : coeff 7 S = -498 := by linarith
  have f0 := f 0
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7] at f0
  have g0 : constantCoeff G = 0 := by linarith
  have f1 := f 1
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7, g0] at f1
  have g1 : coeff 1 G = 1 := by linarith
  have f2 := f 2
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7, g0, g1] at f2
  have g2 : coeff 2 G = 1 := by linarith
  have f3 := f 3
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7, g0, g1, g2] at f3
  have g3 : coeff 3 G = 2 := by linarith
  have f4 := f 4
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7, g0, g1, g2, g3] at f4
  have g4 : coeff 4 G = 6 := by linarith
  have f5 := f 5
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7, g0, g1, g2, g3, g4] at f5
  have g5 : coeff 5 G = 17 := by linarith
  have f6 := f 6
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7, g0, g1, g2, g3, g4, g5] at f6
  have g6 : coeff 6 G = 54 := by linarith
  have f7 := f 7
  simp [coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_one, coeff_X, lit, h0, h0c, s1, s2, s3, s4, s5, s6, s7, g0, g1, g2, g3, g4, g5, g6] at f7
  have g7 : coeff 7 G = 178 := by linarith
  simp only [g1, g2, g3, g4, g5, g6, g7] at h7
  norm_num at h7
