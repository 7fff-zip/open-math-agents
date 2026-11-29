import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2.H1 := by
  intro p q e hp _hodd _hne0 hd2 hnd
  have he0 : e ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hpow1 : (q : ZMod (p ^ 2)) ^ (2 * e) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
  have hunit : IsUnit (q : ZMod (p ^ 2)) :=
    isUnit_iff_exists_inv.mpr ⟨(q : ZMod (p ^ 2)) ^ (2 * e - 1), by
      rw [← pow_succ', show 2 * e - 1 + 1 = 2 * e by omega, hpow1]⟩
  have hcop2 : Nat.Coprime q (p ^ 2) := (ZMod.isUnit_iff_coprime q (p ^ 2)).mp hunit
  have hcop : Nat.Coprime q p := hcop2.coprime_dvd_right (dvd_pow_self p (by decide))
  have htot : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]
    ring
  have hpow_tot : (q : ZMod (p ^ 2)) ^ (p * (p - 1)) = 1 := by
    rw [← htot]
    have hmod : q ^ Nat.totient (p ^ 2) ≡ 1 [MOD p ^ 2] := Nat.ModEq.pow_totient hcop2
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  exact ⟨hcop, orderOf_dvd_iff_pow_eq_one.mpr hpow_tot⟩
