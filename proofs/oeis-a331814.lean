import OMAStatements.S_oeis_a331814

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a331814.main := by
  intro n _
  by_cases h : n < 27
  · interval_cases n <;> decide
  · have h0 : OMA.S_oeis_a331814.a n = 0 := by
      simp [OMA.S_oeis_a331814.a]
      apply List.getD_eq_default
      simp
      omega
    rw [h0]
    simp
