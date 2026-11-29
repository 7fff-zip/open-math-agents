import OMAStatements.S_mo_290898

-- n = b = 1, M = 0, r = 0: every selected 1 x 1 matrix has entry +-1, so det /= 0 and rank 1 > 0.
open OMA.S_mo_290898 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290898.main) := fun h => by
  have hb : ∀ i j : Fin 1, |(0 : Mat 1) i j| ≤ bound 1 := by norm_num [bound]
  obtain ⟨σ, -, u, v, hr, -⟩ := h 1 1 0 0 (by decide) (by decide) 0 (by simp [Matrix.IsSymm]) (by simp) hb fun x => by simp
  have := Matrix.rank_of_det_ne_zero (A := select 0 hb σ u v) (by
    rw [Matrix.det_fin_one]; change (σ ⟨0, hb 0 0⟩).val u v ≠ 0
    rcases (σ ⟨0, hb 0 0⟩).2 u v with e | e <;> rw [e] <;> decide)
  simp at this; omega
