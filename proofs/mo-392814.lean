import OMAStatements.S_mo_392814
import Mathlib

open Matrix

namespace OMA.P_mo_392814

open OMA.S_mo_392814

private theorem main :
    (∀ (n d : ℕ) (P : Matrix (Fin n) (Fin d) ℝ), (∀ i, 0 < rowNorm P i) →
      (normalizeRows P).transpose * normalizeRows P =
        P.transpose * diagonal (fun i ↦ ((rowNorm P i)⁻¹) ^ 2) * P) ∧
    (∃ P Q : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ i, 0 < rowNorm P i ∧ 0 < rowNorm Q i) ∧
      P.transpose * P = Q.transpose * Q ∧
      ((normalizeRows P).transpose * normalizeRows P).det ≠
        ((normalizeRows Q).transpose * normalizeRows Q).det) := by
  constructor
  · intro n d P _
    let D := diagonal (fun i ↦ (rowNorm P i)⁻¹)
    have hN : normalizeRows P = D * P := by
      ext i j
      simp [normalizeRows, D, diagonal_mul, div_eq_mul_inv, mul_comm]
    rw [hN, transpose_mul]
    have hD : D.transpose = D := diagonal_transpose _
    rw [hD, Matrix.mul_assoc P.transpose D, ← Matrix.mul_assoc D,
      ← Matrix.mul_assoc P.transpose]
    simp only [D, diagonal_mul_diagonal, pow_two]
  · let P : Matrix (Fin 2) (Fin 2) ℝ := !![3 * Real.sqrt 2, 0; 0, 4 * Real.sqrt 2]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![3, 4; -3, 4]
    have h3 : 0 < (3 : ℝ) * Real.sqrt 2 := by positivity
    have h4 : 0 < (4 : ℝ) * Real.sqrt 2 := by positivity
    have hp0 : rowNorm P 0 = 3 * Real.sqrt 2 := by
      simp [rowNorm, P, Fin.sum_univ_two]
    have hp1 : rowNorm P 1 = 4 * Real.sqrt 2 := by
      simp [rowNorm, P, Fin.sum_univ_two]
    have hs25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    have hq (i : Fin 2) : rowNorm Q i = 5 := by
      fin_cases i <;> norm_num [rowNorm, Q, Fin.sum_univ_two, hs25]
    refine ⟨P, Q, ?_, ?_, ?_⟩
    · intro i
      rw [hq]
      fin_cases i
      · change 0 < rowNorm P 0 ∧ 0 < (5 : ℝ)
        exact ⟨hp0.symm ▸ h3, by norm_num⟩
      · change 0 < rowNorm P 1 ∧ 0 < (5 : ℝ)
        exact ⟨hp1.symm ▸ h4, by norm_num⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, mul_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] <;> norm_num
    · have hP : normalizeRows P = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [normalizeRows, P, hp0, hp1, h3.ne', h4.ne']
      have hQ : normalizeRows Q = !![(3 : ℝ) / 5, 4 / 5; -3 / 5, 4 / 5] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [normalizeRows, hq, Q]
      rw [hP, hQ]
      simp only [transpose_one, one_mul, det_one, det_mul, det_transpose, det_fin_two_of]
      norm_num

end OMA.P_mo_392814

theorem OMA.solution : type_of% @OMA.S_mo_392814.main := OMA.P_mo_392814.main
