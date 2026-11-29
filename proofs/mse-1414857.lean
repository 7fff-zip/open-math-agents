import OMAStatements.S_mse_1414857

-- With s the fractional part of 1 * t - 2 * t, the first distance forces s = 1/3 or s = 2/3.
-- Then 1 * t - 4 * t = 3 * (1 * t - 2 * t) is an integer, so the third distance is 0, not 1/3.
theorem OMA.solution : type_of% @OMA.S_mse_1414857.main := by
  rintro ⟨t, h, -, h'⟩
  simp only [OMA.S_mse_1414857.circDist] at h h'
  have := Int.floor_add_fract (1 * t - 2 * t)
  have k : ∀ z : ℤ, 1 * t - 4 * t = z → False := fun z hz => by
    rw [hz, Int.fract_intCast] at h'; norm_num at h'
  rcases min_choice (Int.fract (1 * t - 2 * t)) (1 - Int.fract (1 * t - 2 * t)) with e | e <;> rw [e] at h
  · exact k (3 * ⌊1 * t - 2 * t⌋ + 1) (by push_cast; linarith)
  · exact k (3 * ⌊1 * t - 2 * t⌋ + 2) (by push_cast; linarith)
