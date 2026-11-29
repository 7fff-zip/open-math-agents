import OMAStatements.S_oeis_a269018

-- Parity of k: k = 2j gives 4^j + 1 (j = 0: p = 2; else a Fermat prime above 3), k = 2j+1 gives 2*4^j - 3,
-- which is 2 mod 3 since 3 | 4^j - 1. Conversely an A176680 term with even n would be 1 mod 3.
open OMA.S_oeis_a269018 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269018.main := fun p => by
  have h4 (j : ℕ) : (3:ℤ) ∣ 2 ^ (2 * j) - 1 := by simpa [pow_mul] using sub_dvd_pow_sub_pow (4:ℤ) 1 j
  constructor
  · rintro ⟨hp, k, hk⟩
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [Even.neg_one_pow (even_two_mul j)] at hk
      have e : p = 2 ^ (2 * j) + 1 := by zify; linarith
      rcases j with _ | j
      · exact .inl (by simpa using e)
      obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime one_lt_two (by omega) (e ▸ hp)
      have := (2 * (j + 1)).lt_two_pow_self
      exact .inr (.inl ⟨⟨hp, m, hm ▸ e⟩, by omega⟩)
    · rw [Odd.neg_one_pow (odd_two_mul_add_one j)] at hk
      have := h4 j
      exact .inr (.inr ⟨hp, by rw [pow_succ] at hk; omega, _, by linarith⟩)
  · rintro (rfl | ⟨⟨hp, _ | m, rfl⟩, hne⟩ | ⟨hp, hmod, n, hn⟩)
    · exact ⟨Nat.prime_two, 0, by norm_num⟩
    · cases hne rfl
    · exact ⟨hp, 2 ^ (m+1), by simp [Nat.even_pow]; ring⟩
    · rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
      · have := h4 i; omega
      · exact ⟨hp, _, by rw [Odd.neg_one_pow (odd_two_mul_add_one i)]; linarith⟩
