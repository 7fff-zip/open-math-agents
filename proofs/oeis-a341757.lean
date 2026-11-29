import OMAStatements.S_oeis_a341757

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a341757.main) := by
  intro h
  have h6 : OMA.S_oeis_a341757.a 6 = 486 := (h 1 (by decide)).2.2
  have h9 : OMA.S_oeis_a341757.a 9 = 4886 := (h 2 (by decide)).2.2
  have bound := (h 2 (by decide)).1
  change |(OMA.S_oeis_a341757.a 9 : ℝ) / 10 - (OMA.S_oeis_a341757.a 6 : ℝ)| ≤ 1 at bound
  rw [h9, h6] at bound
  norm_num at bound
