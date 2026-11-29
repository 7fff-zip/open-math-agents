import OMAStatements.S_mo_172292

-- The recurrence forces a 0 0 = 1 and a 0 2 = -1/25025, which are not congruent mod 4 (n = 1).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172292.main) := fun ⟨a, ⟨h, r⟩, c⟩ =>
  (fun i j k l m t => by
    simp at i j k l m
    norm_num [OMA.S_mo_172292.ratCongruent, h, show a 0 2 = -1/25025 by linarith] at t) (r 1 0) (r 0 1) (r 2 0) (r 1 1) (r 0 2) (c 1 0 0 0 2)
