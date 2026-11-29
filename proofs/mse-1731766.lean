import OMAStatements.S_mse_1731766

open OMA.S_mse_1731766

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_1731766.main) := by
  intro h
  -- Three runners with lap counts 1, 2, 3: the others of runner 3 return to the start at
  -- every integer time, and so does runner 3 itself.
  obtain ⟨n, -, hd⟩ := h 3 (by norm_num) ![1, 2, 3] (by decide) (by decide) (by decide) 2
  have hg : (((Finset.univ.erase (2 : Fin 3)).gcd ![1, 2, 3] : ℕ) : ℝ) = 1 := by
    have : (Finset.univ.erase (2 : Fin 3)).gcd ![1, 2, 3] = 1 := by decide
    rw [this]; norm_num
  have h0 : distToStart (((![1, 2, 3] : Fin 3 → ℕ) 2 : ℝ) * ((n : ℝ) * returnTime ![1, 2, 3] 2)) = 0 := by
    unfold distToStart returnTime
    rw [hg]
    have : (((![1, 2, 3] : Fin 3 → ℕ) 2 : ℕ) : ℝ) * ((n : ℝ) * (1 / 1)) = ((3 * n : ℕ) : ℝ) := by
      simp
    rw [this, round_natCast]; simp
  rw [h0] at hd
  norm_num at hd
