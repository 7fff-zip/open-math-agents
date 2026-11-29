import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R3
import Mathlib

private lemma two_adic_step {d e : ℕ} (hd0 : d ≠ 0) (he0 : e ≠ 0) (hd2 : d ∣ 2 * e) (hnd : ¬ d ∣ e) :
    2 ^ (padicValNat 2 e + 1) ∣ d := by
  rw [← Nat.factorization_def e Nat.prime_two]
  have hgt : e.factorization 2 < d.factorization 2 := by
    by_contra hnot
    push Not at hnot
    have hpow_dvd : 2 ^ d.factorization 2 ∣ e :=
      (Nat.prime_two.pow_dvd_iff_le_factorization he0).mpr hnot
    have hodd_dvd : ordCompl[2] d ∣ 2 * e := (Nat.ordCompl_dvd d 2).trans hd2
    have hcop : Nat.Coprime (ordCompl[2] d) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hd0)).symm
    have hodd_e : ordCompl[2] d ∣ e := hcop.dvd_of_dvd_mul_left hodd_dvd
    have hcop_pow : Nat.Coprime (2 ^ d.factorization 2) (ordCompl[2] d) :=
      (hcop.symm).pow_left (d.factorization 2)
    have hprod : 2 ^ d.factorization 2 * ordCompl[2] d = d :=
      Nat.ordProj_mul_ordCompl_eq_self d 2
    exact hnd (hprod ▸ hcop_pow.mul_dvd_of_dvd_of_dvd hpow_dvd hodd_e)
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr (by omega)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R2_H2_R3.H1 := by
  intro p q e hp _hodd hne0 hd2 hnd
  have he0 : e ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  haveI : Fact p.Prime := ⟨hp⟩
  have hpow2 : (q : ZMod p) ^ (2 * e) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd2
  have hpow1_ne : (q : ZMod p) ^ e ≠ 1 := fun h => hnd (orderOf_dvd_iff_pow_eq_one.mpr h)
  have hsq : ((q : ZMod p) ^ e) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact hpow2
  have hqe_neg1 : (q : ZMod p) ^ e = -1 :=
    (sq_eq_one_iff.mp hsq).resolve_left hpow1_ne
  have hq0 : (q : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by omega)] at hpow2
    exact zero_ne_one hpow2
  have hord_fermat : orderOf (q : ZMod p) ∣ p - 1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hq0)
  exact ⟨hqe_neg1, (two_adic_step hne0 he0 hd2 hnd).trans hord_fermat⟩
