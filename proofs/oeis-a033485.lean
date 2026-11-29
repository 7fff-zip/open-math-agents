import OMAStatements.S_oeis_a033485

-- The second conjecture fails: A (2^j) = 1 and a n >= n (strong induction), so a (2^j) / A (2^j) >= 2^j > j > B.
open OMA.S_oeis_a033485 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a033485.main) := fun ⟨_, B, hB⟩ => by
  have le (n) : n ≤ a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      iterate 2 simp [a]
      have := ih (n+1) (by omega); have := ih ((n+2)/2) (by omega); rw [a]; omega
  obtain ⟨j, hj⟩ := exists_nat_gt B
  have := hB (2^j) Nat.one_le_two_pow
  rw [A, if_pos ⟨j, rfl⟩, div_one] at this
  have : (j:ℝ) ≤ a (2^j) := by exact_mod_cast j.lt_two_pow_self.le.trans (le _)
  linarith
