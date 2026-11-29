import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R3.H1 := by
  intro p q r hp hodd
  haveI : Fact p.Prime := ⟨hp⟩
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
  constructor
  · intro hdvd
    have hrpos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hdvd
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact hp.ne_one h1
      · exact hodd h2
    have hz : ((1 + q ^ r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
    have hneg : (q : ZMod p) ^ r = -1 := by
      push_cast at hz
      exact eq_neg_of_add_eq_zero_right hz
    have hpow2 : (q : ZMod p) ^ (2 * r) = 1 := by
      rw [mul_comm, pow_mul, hneg]
      norm_num
    have hord_pos : 0 < orderOf (q : ZMod p) :=
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 * r, by omega, hpow2⟩)
    refine ⟨hord_pos.ne', orderOf_dvd_iff_pow_eq_one.mpr hpow2, ?_⟩
    intro hd
    exact hneg_ne1 (hneg ▸ orderOf_dvd_iff_pow_eq_one.mp hd)
  · rintro ⟨_, hd2, hnd⟩
    have hpow2 : (q : ZMod p) ^ (2 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
    have hpow1 : (q : ZMod p) ^ r ≠ 1 := fun h => hnd (orderOf_dvd_iff_pow_eq_one.mpr h)
    have hsq : ((q : ZMod p) ^ r) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm]
      exact hpow2
    have hneg : (q : ZMod p) ^ r = -1 := (sq_eq_one_iff.mp hsq).resolve_left hpow1
    have hz : ((1 + q ^ r : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [hneg]
      ring
    exact (ZMod.natCast_eq_zero_iff (1 + q ^ r) p).mp hz
