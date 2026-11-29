import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R2.H1 := by
  intro p q e hp _hodd hne0 hd2 hnd
  have he0 : e ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow1 : (q : ZMod p) ^ (2 * e) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hpow1
    exact zero_ne_one hpow1
  have hcop : Nat.Coprime q p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    exact hq0 ((ZMod.natCast_eq_zero_iff q p).mpr hd)
  have hfermat : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  exact ⟨hcop, orderOf_dvd_iff_pow_eq_one.mpr hfermat⟩
