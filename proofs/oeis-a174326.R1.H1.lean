import OMAReductions.R_oeis_a174326_R1

/-! Finite verification: the three specified generalized Fermat values have nontrivial factors. -/
-- Credit: @jaredwilder

theorem OMA.solution : OMA.R_oeis_a174326_R1.H1 := by
  intro k hlow hhigh
  interval_cases k
  · rw [show 3 ^ (2 ^ 3) + 2 ^ (2 ^ 3) = 401 * 17 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show 3 ^ (2 ^ 4) + 2 ^ (2 ^ 4) = 14177 * 3041 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
  · rw [show 3 ^ (2 ^ 5) + 2 ^ (2 ^ 5) = 1607133116929 * 1153 by norm_num]
    exact Nat.not_prime_mul (by norm_num) (by norm_num)
