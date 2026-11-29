import OMAStatements.S_mo_295663

-- Forward: both totals are the sum of all entries. Backward: the diagonal matrix of R plus C - R added to row 0.
theorem OMA.solution : type_of% @OMA.S_mo_295663.main := fun n C R => ⟨fun ⟨M, a, b⟩ => by simp [← a, ← b, Finset.sum_comm], fun h =>
  ⟨fun i j => (if i = j then R i else 0) + if i = ⟨0, j.pos⟩ then C j - R j else 0, fun j => by simp [Finset.sum_add_distrib], fun i => by simp [Finset.sum_add_distrib, Fin.eq_mk_iff_val_eq, h]⟩⟩
