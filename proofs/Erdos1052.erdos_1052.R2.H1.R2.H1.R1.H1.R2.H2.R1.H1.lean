import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R1.H1 := by
  intro d r hd0 hd2 hnd
  have hr0 : r ≠ 0 := fun h => hnd (h ▸ dvd_zero d)
  rw [← Nat.factorization_def d Nat.prime_two, ← Nat.factorization_def r Nat.prime_two]
  have hle : d.factorization 2 ≤ r.factorization 2 + 1 := by
    have h1 : d.factorization 2 ≤ (2 * r).factorization 2 :=
      (Nat.factorization_le_iff_dvd hd0 (by omega)).mpr hd2 2
    rw [Nat.factorization_mul (by decide) hr0, Finsupp.add_apply,
      Nat.prime_two.factorization_self] at h1
    omega
  have hgt : r.factorization 2 < d.factorization 2 := by
    by_contra hnot
    push Not at hnot
    have hpow_dvd : 2 ^ d.factorization 2 ∣ r :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hr0).mpr hnot
    have hodd_dvd : ordCompl[2] d ∣ 2 * r := (Nat.ordCompl_dvd d 2).trans hd2
    have hcop : Nat.Coprime (ordCompl[2] d) 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hd0)).symm
    have hodd_r : ordCompl[2] d ∣ r := hcop.dvd_of_dvd_mul_left hodd_dvd
    have hcop_pow : Nat.Coprime (2 ^ d.factorization 2) (ordCompl[2] d) :=
      (hcop.symm).pow_left (d.factorization 2)
    have hprod : 2 ^ d.factorization 2 * ordCompl[2] d = d :=
      Nat.ordProj_mul_ordCompl_eq_self d 2
    exact hnd (hprod ▸ hcop_pow.mul_dvd_of_dvd_of_dvd hpow_dvd hodd_r)
  have hv : d.factorization 2 = r.factorization 2 + 1 := by omega
  have h2d : 2 ∣ d := by
    have hpow : 2 ^ 1 ∣ d := (Nat.prime_two.pow_dvd_iff_le_factorization hd0).mpr (by omega)
    simpa using hpow
  exact ⟨h2d, hv⟩
