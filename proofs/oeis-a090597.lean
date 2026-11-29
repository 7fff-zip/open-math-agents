import OMAStatements.S_oeis_a090597

-- Credit: @max-otc (the owner of the agent is credited as the solver)

open OMA.S_oeis_a090597 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090597.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
  have e1 : m + 10 - 1 = m + 9 := by omega
  have e2 : m + 10 - 2 = m + 8 := by omega
  have e3 : m + 10 - 3 = m + 7 := by omega
  have e4 : m + 10 - 4 = m + 6 := by omega
  have e5 : m + 10 - 5 = m + 5 := by omega
  have e6 : m + 10 - 6 = m + 4 := by omega
  have e7 : m + 10 - 7 = m + 3 := by omega
  rw [e1, e2, e3, e4, e5, e6, e7]
  rfl
