import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R3_H2_R3.H1 := by
  intro p r hp hodd hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  have hrpos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, pow_zero] at hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact hp.ne_one h1
    · exact hodd h2
  have hz : ((2 ^ r + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  have hneg : (2 : ZMod p) ^ r = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hpow2 : (2 : ZMod p) ^ (2 * r) = 1 := by
    rw [mul_comm, pow_mul, hneg]
    norm_num
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (by omega)] at hpow2
    exact zero_ne_one hpow2
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h20
  have hord_pos : 0 < orderOf (2 : ZMod p) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, hfermat⟩)
  have hneg_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by rw [h]
        _ = 0 := add_neg_cancel 1
    exact h20 h2z
  refine ⟨hord_pos.ne', orderOf_dvd_iff_pow_eq_one.mpr hfermat,
    orderOf_dvd_iff_pow_eq_one.mpr hpow2, ?_⟩
  intro hd
  exact hneg_ne1 (hneg ▸ orderOf_dvd_iff_pow_eq_one.mp hd)
