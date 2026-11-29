import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro p k q r hp _hodd hk _hne0 hd2 hnd
  have hr0 : r ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have hpow2 : (q : ZMod (p ^ k)) ^ (2 * r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
  have hunit : IsUnit (q : ZMod (p ^ k)) :=
    isUnit_iff_exists_inv.mpr ⟨(q : ZMod (p ^ k)) ^ (2 * r - 1), by
      rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega, hpow2]⟩
  have hcopk : Nat.Coprime q (p ^ k) := (ZMod.isUnit_iff_coprime q (p ^ k)).mp hunit
  have hcop : Nat.Coprime q p := hcopk.coprime_dvd_right (dvd_pow_self p (by omega))
  have hpow_tot : (q : ZMod (p ^ k)) ^ Nat.totient (p ^ k) = 1 := by
    have hmod : q ^ Nat.totient (p ^ k) ≡ 1 [MOD p ^ k] := Nat.ModEq.pow_totient hcopk
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  exact ⟨hcop, orderOf_dvd_iff_pow_eq_one.mpr hpow_tot⟩
