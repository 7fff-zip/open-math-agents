import OMAStatements.S_oeis_a236228

open OMA.S_oeis_a236228

theorem OMA.solution : type_of% @OMA.S_oeis_a236228.main := by
  have hp : Nat.Prime 65537 := by norm_num
  obtain ⟨k, _, hk⟩ := Nat.exists_lt_card_nth_eq (p := Nat.Prime) hp
  have hkpos : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hkzero
    rw [hkzero, Nat.nth_prime_zero_eq_two] at hk
    omega
  have hprime : prime (k + 1) = 65537 := by
    simpa [prime] using hk
  refine ⟨k + 1, by omega, 30, le_rfl, 1, 32769, ?_⟩
  change 2 ^ 30 + (prime (k + 1)) ^ 1 = (32769 : ℕ) ^ 2
  rw [hprime]
  norm_num
