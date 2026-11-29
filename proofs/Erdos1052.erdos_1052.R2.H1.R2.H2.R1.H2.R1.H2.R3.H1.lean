import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R1_H2_R3.H1 := by
  intro p q e hp hodd hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hepos : 0 < e := by
    by_contra h0
    have he0 : e = 0 := by omega
    rw [he0, pow_zero] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  have hz : ((1 + q ^ e : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hneg : (q : ZMod p) ^ e = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_right hz
  have hpow2 : (q : ZMod p) ^ (2 * e) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hpow2
    exact zero_ne_one hpow2
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hred : (q : ZMod p) ^ (e % (p - 1)) = (q : ZMod p) ^ e := by
    conv_rhs => rw [← Nat.mod_add_div e (p - 1)]
    rw [pow_add, pow_mul, hfermat, one_pow, mul_one]
  have hferm_dvd : p ∣ 1 + q ^ (e % (p - 1)) := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    push_cast
    rw [hred, hneg]
    ring
  have hneg_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [h]
        _ = 0 := add_neg_cancel 1
    have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  refine ⟨hferm_dvd, orderOf_dvd_iff_pow_eq_one.mpr hfermat,
    orderOf_dvd_iff_pow_eq_one.mpr hpow2, ?_⟩
  intro hd
  exact hneg_ne1 (hneg ▸ orderOf_dvd_iff_pow_eq_one.mp hd)
