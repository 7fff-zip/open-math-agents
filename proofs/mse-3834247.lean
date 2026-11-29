import OMAStatements.S_mse_3834247

-- Key fact: n is coprime to phi(n), since phi(n) | n - 1. Each part follows from a prime dividing both.
theorem OMA.solution : type_of% @OMA.S_mse_3834247.main := fun n h q d =>
  have c := ((Nat.coprime_self_sub_right h.le).2 (by simp)).coprime_dvd_right d
  ⟨(c.symm.coprime_dvd_left (Nat.totient_even (Nat.lt_of_le_of_ne h (mt (·▸Nat.prime_two) q))).two_dvd).odd_of_left,
    Nat.squarefree_iff_prime_squarefree.2 fun p hp h => hp.not_dvd_one (c ▸ Nat.dvd_gcd (dvd_of_mul_left_dvd h) (dvd_trans ⟨_, Nat.totient_mul_of_prime_of_dvd hp dvd_rfl⟩ (Nat.totient_dvd_of_dvd h))),
    c, fun p q hp hq a b d => hp.not_dvd_one (c ▸ Nat.dvd_gcd a (d.trans (Nat.totient_prime hq ▸ Nat.totient_dvd_of_dvd b)))⟩
