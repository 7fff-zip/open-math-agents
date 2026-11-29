import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R1_H3_R2.H1 := by
  intro a z ha1 hzpr hz2 d hd0 hord_ev hda hqodd
  haveI : Fact z.Prime := ⟨hzpr⟩
  have hz3 : 3 ≤ z := by
    have := hzpr.two_le
    omega
  have hnotdvd : ¬ z ∣ 2 := by
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h2ne : (2 : ZMod z) ≠ 0 := fun h =>
    hnotdvd ((ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h))
  have hfermat : (2 : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hord_dvd : orderOf (2 : ZMod z) ∣ z - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have h2d_eq : 2 * d = orderOf (2 : ZMod z) := by
    obtain ⟨k, hk⟩ := hord_ev
    dsimp only [d]
    omega
  have h2ddvd : 2 * d ∣ z - 1 := by
    rw [h2d_eq]
    exact hord_dvd
  have h2dle : 2 * d + 1 ≤ z := two_mul_add_one_le_of_dvd_sub hzpr hz2 h2ddvd
  have hmul : d * (a / d) = a := Nat.mul_div_cancel' hda
  have hq0 : a / d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    omega
  have hnot2 : ¬ 2 ∣ a / d := by
    obtain ⟨k, hk⟩ := hqodd
    omega
  have hqfac : (a / d).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
  have hv2 : d.factorization 2 = a.factorization 2 := by
    conv_rhs => rw [← hmul]
    rw [Nat.factorization_mul hd0.ne' hq0, Finsupp.add_apply, hqfac, add_zero]
  have h2pow : 2 ^ (a.factorization 2 + 1) + 1 ≤ z := by
    have hdvd2 : 2 ^ d.factorization 2 ∣ d := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ two_ne_zero) hd0.ne']
      intro q
      rw [Nat.prime_two.factorization_pow, Finsupp.single_apply]
      split_ifs with hq
      · subst hq; exact le_rfl
      · exact Nat.zero_le _
    have hle_d : 2 ^ d.factorization 2 ≤ d := Nat.le_of_dvd hd0 hdvd2
    rw [hv2] at hle_d
    have hle_2d : 2 ^ (a.factorization 2 + 1) ≤ 2 * d := by
      rw [pow_succ']
      exact Nat.mul_le_mul_left 2 hle_d
    omega
  exact ⟨h2ddvd, h2dle, hv2, h2pow⟩
