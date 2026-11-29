import OMAStatements.S_oeis_a320497

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a320497.main := by
  intro n hn
  interval_cases n <;> decide
