import OMAStatements.S_oeis_a111869

-- Builds on the proofs in #14572 and #37234. Use the Catalan divisibility
-- for the witness and the prime-power bound for minimality.

private theorem odd_factor (j : ℕ) : 2 * j + 1 ∣ (j + 1).centralBinom := by
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.succ_pos j)
  rw [Nat.succ_mul_centralBinom_succ]
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    mul_dvd_mul (dvd_mul_left (2 * j + 1) 2) (Nat.succ_dvd_centralBinom j)

open OMA.S_oeis_a111869 in
theorem OMA.solution : type_of% @OMA.S_oeis_a111869.main := by
  intro p hp hp2
  obtain ⟨j, hsq⟩ := (hp.odd_of_ne_two hp2).pow (n := 2)
  rw [show (p ^ 2 - 1) / 2 + 1 = j + 1 by omega]
  refine IsLeast.csInf_eq ⟨⟨by omega, hsq ▸ odd_factor j⟩, ?_⟩
  rintro k ⟨hk, hd⟩
  have h := (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero k)).1 hd
  have := (Nat.pow_le_pow_right hp.pos h).trans
    (Nat.pow_factorization_choose_le (n := 2 * k) (k := k) (by omega))
  omega
