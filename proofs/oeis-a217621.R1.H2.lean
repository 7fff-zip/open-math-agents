import OMAReductions.R_oeis_a217621_R1

theorem OMA.solution : OMA.R_oeis_a217621_R1.H2 := by
  intro n _ h _
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hs : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hr with hr | hr | hr <;> norm_num [hr]
  unfold OMA.S_oeis_a217621.f at h
  omega
