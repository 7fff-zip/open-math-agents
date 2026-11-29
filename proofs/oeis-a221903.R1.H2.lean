import OMAReductions.R_oeis_a221903_R1

theorem OMA.solution : OMA.R_oeis_a221903_R1.H2 := by
  intro n _ _ h _
  unfold OMA.S_oeis_a221903.f at h
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hs : n ^ 2 % 3 = 0 ∨ n ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod]
    rcases hr with hr | hr | hr <;> rw [hr] <;> decide
  omega
