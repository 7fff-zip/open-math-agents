import OMAStatements.S_mo_290383

-- M = 1 (rank 2, r = 1): rank <= 1 forces det P = det Q = 0, and with P = 1 + Q this gives 1 + Q 0 0 + Q 1 1 = 0,
-- impossible for nonnegative Q.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290383.main) := fun h => by
  obtain ⟨P, Q, -, hQ, hP, hQr, e⟩ := h 2 1 1 (fun i j => ite_nonneg zero_le_one le_rfl) (by simp)
  obtain rfl := sub_eq_iff_eq_add.1 e.symm
  have hdet (A : Matrix (Fin 2) (Fin 2) ℚ) (hA : A.rank ≤ 1) : A.det = 0 := by_contra fun h => by
    have := Matrix.rank_of_det_ne_zero h; simp at this; omega
  have := hdet _ hP; have := hdet _ hQr
  simp [Matrix.det_fin_two] at *
  nlinarith [hQ 0 0, hQ 1 1]
