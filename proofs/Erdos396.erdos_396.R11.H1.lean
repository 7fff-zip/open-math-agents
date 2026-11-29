import OMAReductions.R_Erdos396_erdos_396_R11

/- Kummer (Nat.factorization_choose): if ⌊2n/p^j⌋ is odd then p^j ≤ 2(n mod p^j), i.e. a carry at position j, so the odd positions are a subset of the carry set. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11.H1 := by
  intro n p b hp hb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega) (Nat.log_lt_of_lt_pow (by omega) hb)]
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  refine ⟨hj.1, ?_⟩
  rw [show 2 * n - n = n by omega]
  have hq : 0 < p ^ j := pow_pos hp.pos j
  by_contra hc
  rw [not_le] at hc
  have e : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have := Nat.mod_add_div n (p ^ j); linarith
  have h2 : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
    rw [e, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega)]; ring
  have := hj.2
  rw [h2] at this
  exact (Nat.not_even_iff_odd.mpr this) (even_two_mul _)
