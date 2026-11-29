import OMAReductions.R_oeis_a217494_R1

theorem OMA.solution : OMA.R_oeis_a217494_R1.H2 := by
  intro n _ h
  unfold OMA.S_oeis_a217494.f at h
  rw [Nat.add_mod, Nat.add_mod (2 * n ^ 2), Nat.mul_mod 2, Nat.pow_mod,
    Nat.mul_mod 34] at h
  have cases3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases3 with r | r | r <;> norm_num [r] at h
