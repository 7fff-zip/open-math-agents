import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R1_H2_R3.H1 := by
  intro p q e hp hodd hdvd2
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hdvd : p ∣ 1 + q ^ e := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hdvd2
  have hepos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  have hz : ((1 + q ^ e : ℕ) : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
  have hneg : (q : ZMod (p ^ 2)) ^ e = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hpow2 : (q : ZMod (p ^ 2)) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hord_pos : 0 < orderOf (q : ZMod (p ^ 2)) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * e, by omega, hpow2⟩)
  have hneg_ne1 : (-1 : ZMod (p ^ 2)) ≠ 1 := by
    intro h
    have h2z : (2 : ZMod (p ^ 2)) = 0 := by
      calc (2 : ZMod (p ^ 2)) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [h]
        _ = 0 := add_neg_cancel 1
    have hp2 : p ^ 2 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ 2)).mp (by simpa using h2z)
    have hle : p ^ 2 ≤ 2 := Nat.le_of_dvd (by decide) hp2
    nlinarith [hp.two_le]
  have hunit : IsUnit (q : ZMod (p ^ 2)) := isUnit_iff_exists_inv.mpr ⟨(q : ZMod (p ^ 2)) ^ (2 * e - 1), by rw [← pow_succ', show 2 * e - 1 + 1 = 2 * e by omega, hpow2]⟩
  have hcop2 : Nat.Coprime q (p ^ 2) := (ZMod.isUnit_iff_coprime q (p ^ 2)).mp hunit
  have htot : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
    ring
  have hpow_tot : (q : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    rw [← htot]
    exact (by have hmod : q ^ Nat.totient (p ^ 2) ≡ 1 [MOD p ^ 2] := Nat.ModEq.pow_totient hcop2; simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod)
  refine ⟨hord_pos.ne', orderOf_dvd_iff_pow_eq_one.mpr hpow2, ?_,
    orderOf_dvd_iff_pow_eq_one.mpr hpow_tot⟩
  intro hd
  exact hneg_ne1 (hneg ▸ orderOf_dvd_iff_pow_eq_one.mp hd)
