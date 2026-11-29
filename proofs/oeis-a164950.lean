import OMAStatements.S_oeis_a164950

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a164950.main := by
  intro n hn
  have h : ¬ n ≤ 4 := by omega
  unfold OMA.S_oeis_a164950.a
  by_cases hq : n % 6 = 0 ∨ n % 6 = 4 ∨ n % 6 = 5
  · simp [h, hq]
  · simp [h, hq]
