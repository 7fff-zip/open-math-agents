import OMAStatements.S_mo_86662
import Mathlib

open OMA.S_mo_86662

theorem OMA.solution : type_of% @OMA.S_mo_86662.main := by
  intro n p
  constructor
  · rintro ⟨A, hs, rfl⟩
    refine ⟨A, hs, rfl, ?_⟩
    let B := A.map (Int.castRingHom ℝ)
    have hB : B.IsHermitian := by
      ext i j
      change (A j i : ℝ) = (A i j : ℝ)
      rw [hs.apply]
    rw [← Matrix.charpoly_map]
    let C : ℝ := B.charpoly.cauchyBound
    have hC : 0 ≤ C := B.charpoly.cauchyBound.coe_nonneg
    have ev (k : Fin n) : ‖hB.eigenvalues k‖ ≤ C := by
      have hroot := Matrix.mem_spectrum_iff_isRoot_charpoly.1 (hB.eigenvalues_mem_spectrum_real k)
      exact_mod_cast (hroot.norm_lt_cauchyBound B.charpoly_monic.ne_zero).le
    let U : Matrix (Fin n) (Fin n) ℝ := hB.eigenvectorUnitary
    have hu (i j : Fin n) : ‖U i j‖ ≤ 1 := entry_norm_bound_of_unitary hB.eigenvectorUnitary.property i j
    intro i j
    change ‖B i j‖ ≤ n * C
    have hentry : B i j = ∑ k, (U i k * hB.eigenvalues k) * U j k := by
      conv_lhs => rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rw [Matrix.mul_apply]
      simp [Matrix.mul_diagonal, U, Matrix.star_apply]
    rw [hentry]
    calc
      _ ≤ ∑ k : Fin n, ‖U i k * hB.eigenvalues k * U j k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, C := by
        apply Finset.sum_le_sum
        intro k _
        simp only [norm_mul]
        calc
          _ ≤ (1 * C) * 1 := by gcongr <;> first | exact hu _ _ | exact ev _
          _ = C := by ring
      _ = _ := by simp
  · rintro ⟨A, hA, hp, _⟩
    exact ⟨A, hA, hp⟩
