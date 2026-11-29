import OMAStatements.S_mo_281675
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281675.main) := by
  intro h
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0] with hM
  have hnn : ∀ i j, 0 ≤ M i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hsq : M ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hirr : M.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    by_cases hij : i = j
    · exact ⟨2, by norm_num, by subst hij; rw [hsq]; simp⟩
    · refine ⟨1, by norm_num, ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all [M]
  obtain ⟨G, hG, hpos⟩ := h 2 M hnn hirr
  have htr : (G * M * G⁻¹).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.one_mul]
  have h0 : M.trace = 0 := by simp [M, Matrix.trace, Fin.sum_univ_two]
  have : 0 < (G * M * G⁻¹).trace := by
    rw [Matrix.trace, Fin.sum_univ_two]; exact add_pos (hpos 0 0) (hpos 1 1)
  linarith
