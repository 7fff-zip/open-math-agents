import OMAStatements.S_mo_454212

-- Weights t, -(t+1), 1 on g⁻¹, 1, h give a nonnegative quadratic in t; its discriminant bound,
-- written in terms of the square roots, gives the triangle inequality via nlinarith.
open Real in
theorem OMA.solution : type_of% @OMA.S_mo_454212.main := by
  intro G _ d ⟨hn, hz, hi, H⟩ g h
  have := discrim_le_zero (a := d g) (b := d g + d h - d (g * h)) (c := d h) fun t => by
    linarith [by simpa [Fin.sum_univ_three, ← mul_inv_rev, hi, hz] using H 3 ![g⁻¹, 1, h] ![t, -(t+1), 1]]
  rw [discrim, ← sq_sqrt (hn g), ← sq_sqrt (hn h)] at this
  rw [sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg (sqrt_nonneg (d g)) (sqrt_nonneg (d h))]
