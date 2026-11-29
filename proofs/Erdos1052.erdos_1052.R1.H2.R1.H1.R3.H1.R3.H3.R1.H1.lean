import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R3.H3.R1.H1: the order of 2 modulo an odd prime z. With
-- o = ord_z(2) even and d = o / 2 we have o = 2 d, and o divides z - 1 because 2 is a unit mod z, so
-- 2 d | z - 1 and 2 d + 1 <= z. Writing a = d (a / d) with a / d odd gives v_2(d) = v_2(a). Finally
-- 2 ^ v_2(d) divides d, so 2 ^ (v_2(a) + 1) divides 2 d, hence z - 1, which gives the last bound.

namespace OMAStepE1052Ord

theorem main (a z : ℕ) (hz : z.Prime) (hz2 : z ≠ 2) (hd : 0 < orderOf (2 : ZMod z) / 2)
    (hev : Even (orderOf (2 : ZMod z))) (hda : orderOf (2 : ZMod z) / 2 ∣ a)
    (hodd : Odd (a / (orderOf (2 : ZMod z) / 2))) :
    2 * (orderOf (2 : ZMod z) / 2) ∣ z - 1 ∧ 2 * (orderOf (2 : ZMod z) / 2) + 1 ≤ z ∧
      (orderOf (2 : ZMod z) / 2).factorization 2 = a.factorization 2 ∧
      2 ^ (a.factorization 2 + 1) + 1 ≤ z := by
  have := Fact.mk hz
  have h2 : (2 : ZMod z) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod z) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    rcases (Nat.dvd_prime Nat.prime_two).mp h' with h1 | h1
    · exact hz.one_lt.ne' h1
    · exact hz2 h1
  set d := orderOf (2 : ZMod z) / 2 with hdef
  have ho : 2 * d = orderOf (2 : ZMod z) := Nat.two_mul_div_two_of_even hev
  have hdvd : 2 * d ∣ z - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one h2
  have hz1 : 0 < z - 1 := by
    have := hz.two_le
    omega
  have hle : 2 * d ≤ z - 1 := Nat.le_of_dvd hz1 hdvd
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Nat.zero_div] at hodd
    exact Nat.not_odd_zero hodd
  have hm0 : a / d ≠ 0 := by
    intro h
    rw [h] at hodd
    exact Nat.not_odd_zero hodd
  have hfac : d.factorization 2 = a.factorization 2 := by
    have hadm : a = d * (a / d) := (Nat.mul_div_cancel' hda).symm
    have hm2 : (a / d).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      have := Nat.odd_iff.mp hodd
      omega
    conv_rhs => rw [hadm]
    rw [Nat.factorization_mul hd.ne' hm0, Finsupp.add_apply, hm2, add_zero]
  refine ⟨hdvd, by omega, hfac, ?_⟩
  have hpow : 2 ^ (a.factorization 2 + 1) ∣ z - 1 := by
    rw [← hfac, pow_succ, mul_comm]
    exact (Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd d 2)).trans hdvd
  have := Nat.le_of_dvd hz1 hpow
  omega

end OMAStepE1052Ord

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R3_H3_R1.H1 := by
  intro a z hz hz2 d hd hev hda hodd
  exact OMAStepE1052Ord.main a z hz hz2 hd hev hda hodd
