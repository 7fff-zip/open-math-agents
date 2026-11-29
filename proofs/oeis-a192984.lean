import OMAStatements.S_oeis_a192984

-- The maximum M = step^[k] n satisfies step M <= M and step (step M) <= M;
-- unfolding step and splitting the cases, omega gives 9 | M.
open OMA.S_oeis_a192984 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192984.main := fun n _ M ⟨⟨k, e⟩, h⟩ => by
  have := h ⟨k+2, rfl⟩; have := h ⟨k+1, rfl⟩
  simp [Function.iterate_succ_apply', step, e] at *
  split_ifs at * <;> omega
