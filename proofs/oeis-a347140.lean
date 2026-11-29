import OMAStatements.S_oeis_a347140

open OMA.S_oeis_a347140

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347140.main) := by
  intro h
  have digits : str 38532 = [3, 8, 5, 3, 2] := by decide
  have pattern : [5, 3, 2] <:+: str 38532 := by
    rw [digits]
    exact ⟨[3, 8], [], rfl⟩
  apply h 38532 (by decide) ⟨[5, 3, 2], by decide, pattern⟩ 6
  rw [digits]
  refine ⟨[8, 5, 3, 2, 1, 1, 1], [], ?_⟩
  decide
