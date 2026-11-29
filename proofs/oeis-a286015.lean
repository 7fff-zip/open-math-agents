import OMAStatements.S_oeis_a286015

open OMA.S_oeis_a286015

-- partTotal t k = k*t + firstRow k; when entry fires, substitute n = k*d + firstRow k and let simp collapse the indicator sum.
theorem OMA.solution : type_of% @OMA.S_oeis_a286015.main := fun n _ => Finset.sum_congr rfl fun j _ => by
  have h1 : ∀ t, partTotal t (j+1) = (j+1)*t + firstRow (j+1) := by simp [partTotal, firstRow, Finset.sum_add_distrib]
  simp only [h1, entry]
  split_ifs with h
  · obtain ⟨d, hd⟩ := h.2
    obtain rfl : n = (j+1)*d + firstRow (j+1) := by omega
    simp [add_comm]
    simp [firstRow, Finset.sum_range_succ, add_mul]
    omega
  · simp
    exact fun t _ e => h ⟨by omega, t, by omega⟩
