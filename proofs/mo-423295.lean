import OMAStatements.S_mo_423295

namespace OMA.P_mo_423295

open Complex Matrix

/-- The degenerate Hermitian matrix `[[1, i], [-i, 1]]`. -/
def H : Matrix (Fin 2) (Fin 2) ℂ := !![1, I; -I, 1]

lemma H_herm : H.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H, Matrix.conjTranspose_apply, Complex.conj_I]

lemma H_det : H.det = 0 := by
  rw [H, Matrix.det_fin_two_of]
  simp [Complex.I_mul_I]

lemma diag_entry (P : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 2) :
    (P * H * P.conjTranspose) k k =
      (P k 0 - I * P k 1) * starRingEnd ℂ (P k 0 - I * P k 1) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, H,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, map_sub, map_mul,
    Complex.conj_I, Complex.star_def]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma row_contra (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P * P.transpose = 1) (k : Fin 2)
    (h : (P * H * P.conjTranspose) k k = 0) : False := by
  rw [diag_entry, Complex.mul_conj, Complex.ofReal_eq_zero, Complex.normSq_eq_zero,
    sub_eq_zero] at h
  have hk := congrFun (congrFun hP k) k
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.one_apply_eq] at hk
  rw [h] at hk
  have : (I * P k 1) * (I * P k 1) + P k 1 * P k 1 = 0 := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [this] at hk
  exact zero_ne_one hk

end OMA.P_mo_423295

open OMA.P_mo_423295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423295.main) := by
  intro h
  obtain ⟨P, hP, hD⟩ := h 2 H H_herm
  have hdet : (P * H * P.conjTranspose).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, H_det]
    ring
  rw [Matrix.det_fin_two, hD (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at hdet
  rcases mul_eq_zero.mp hdet with h0 | h1
  · exact row_contra P hP 0 h0
  · exact row_contra P hP 1 h1
