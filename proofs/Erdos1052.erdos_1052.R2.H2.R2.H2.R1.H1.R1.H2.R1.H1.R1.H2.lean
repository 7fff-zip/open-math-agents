import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @nickolasnielsen23

theorem oma_half_order {q a : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (hd : q ∣ 2 ^ a + 1) :
    q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hz : (2 : ZMod q) ^ a = -1 := by
    have h : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd
    push_cast at h
    linear_combination h
  have hone : (1 : ZMod q) ≠ -1 := by
    intro h
    have hz2 : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination h
    exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp hz2))
  have hpw : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [Nat.mul_comm 2 a, pow_mul, hz]; ring
  have hdvd : orderOf (2 : ZMod q) ∣ 2 * a := orderOf_dvd_of_pow_eq_one hpw
  have hndvd : ¬ orderOf (2 : ZMod q) ∣ a := by
    intro hh
    exact hone (((orderOf_dvd_iff_pow_eq_one).mp hh).symm.trans hz)
  have heven : 2 ∣ orderOf (2 : ZMod q) := by
    by_contra hodd
    have hc : Nat.Coprime (orderOf (2 : ZMod q)) 2 :=
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd))
    exact hndvd (hc.dvd_of_dvd_mul_left hdvd)
  obtain ⟨k, hk⟩ := heven
  have hpos : 0 < orderOf (2 : ZMod q) := by
    rcases Nat.eq_zero_or_pos (orderOf (2 : ZMod q)) with h | h
    · rw [h] at hdvd
      have ha0 : a = 0 := by simpa using hdvd
      subst ha0
      exact absurd (by simpa using hz) hone
    · exact h
  have hkk : orderOf (2 : ZMod q) / 2 = k := by omega
  rw [hkk]
  have hsq : ((2 : ZMod q) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hk]; exact pow_orderOf_eq_one _
  have hne : (2 : ZMod q) ^ k ≠ 1 := by
    intro h
    have := orderOf_le_of_pow_eq_one (by omega : 0 < k) h
    omega
  have hm : (2 : ZMod q) ^ k = -1 := by
    rcases (mul_self_eq_one_iff (a := (2 : ZMod q) ^ k)).mp (by rw [← pow_two]; exact hsq) with h | h
    · exact absurd h hne
    · exact h
  have : ((2 ^ k + 1 : ℕ) : ZMod q) = 0 := by push_cast; rw [hm]; ring
  exact (ZMod.natCast_eq_zero_iff _ q).mp this

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c _ _ M T a S b u h5 h4 hS hprime _ q hq hd
  have hqp := (hprime q hq).1
  have h3 : 3 ≤ q := (Finset.mem_Icc.mp (hS hq)).1
  exact oma_half_order hqp (by omega) hd
