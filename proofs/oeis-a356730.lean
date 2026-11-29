import OMAStatements.S_oeis_a356730

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a356730.main := by
  intro n h1 h2
  interval_cases n <;> first | decide | simp [OMA.S_oeis_a356730.a]
