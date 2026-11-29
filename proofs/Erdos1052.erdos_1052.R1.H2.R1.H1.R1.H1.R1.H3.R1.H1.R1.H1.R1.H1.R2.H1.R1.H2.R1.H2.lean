import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1
import Mathlib

namespace OMA.SolTernarySmoothH2

theorem pow_mod_period (a m n v : ℕ) (h : a ^ m % n = 1 % n) :
    a ^ v % n = a ^ (v % m) % n := by
  have h1 : (a ^ m) ^ (v / m) ≡ 1 ^ (v / m) [MOD n] := Nat.ModEq.pow _ h
  rw [one_pow] at h1
  have h2 := Nat.ModEq.mul_right (a ^ (v % m)) h1
  rw [one_mul, ← pow_mul, ← pow_add, Nat.div_add_mod] at h2
  exact h2

theorem lte_bound (q m c v i : ℕ) [Fact q.Prime] (hq : Odd q) (hm : 0 < m) (hv : 0 < v)
    (hmv : m ∣ v) (hq3 : ¬ q ∣ 3 ^ m) (hdvd1 : q ∣ 3 ^ m - 1)
    (hc : padicValNat q (3 ^ m - 1) = c) (hi : q ^ i ∣ 3 ^ v - 1) : q ^ i ∣ q ^ c * v := by
  obtain ⟨w, rfl⟩ := hmv
  have hw : w ≠ 0 := by
    rintro rfl
    simp at hv
  have h1 : 1 < 3 ^ m := Nat.one_lt_pow hm.ne' (by norm_num)
  have hlte := padicValNat.pow_sub_pow (p := q) (x := 3 ^ m) (y := 1) hq h1 hdvd1 hq3 hw
  rw [one_pow, ← pow_mul] at hlte
  have hne : 3 ^ (m * w) - 1 ≠ 0 := by
    have : 1 < 3 ^ (m * w) := Nat.one_lt_pow (by positivity) (by norm_num)
    omega
  have hle : i ≤ padicValNat q (3 ^ (m * w) - 1) := (padicValNat_dvd_iff_le hne).mp hi
  rw [hlte, hc] at hle
  calc q ^ i ∣ q ^ (c + padicValNat q w) := pow_dvd_pow q hle
    _ = q ^ c * q ^ padicValNat q w := pow_add _ _ _
    _ ∣ q ^ c * (m * w) := Nat.mul_dvd_mul_left _ (Dvd.dvd.mul_left pow_padicValNat_dvd _)

end OMA.SolTernarySmoothH2

open OMA.SolTernarySmoothH2 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro v d hv hvodd hdodd hdvd hsmall
  have hgt : 1 < 3 ^ v := Nat.one_lt_pow hv.ne' (by norm_num)
  have hne : 3 ^ v - 1 ≠ 0 := by omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hne (zero_dvd_iff.mp hdvd)
  obtain ⟨k, hk⟩ := hvodd
  obtain ⟨t, ht⟩ := hdodd
  have m5 : 3 ^ v % 5 = 3 ^ (v % 4) % 5 := pow_mod_period 3 4 5 v (by norm_num)
  have m7 : 3 ^ v % 7 = 3 ^ (v % 6) % 7 := pow_mod_period 3 6 7 v (by norm_num)
  have m11 : 3 ^ v % 11 = 3 ^ (v % 5) % 11 := pow_mod_period 3 5 11 v (by norm_num)
  have m13 : 3 ^ v % 13 = 3 ^ (v % 3) % 13 := pow_mod_period 3 3 13 v (by norm_num)
  have h3v : 3 ∣ 3 ^ v := dvd_pow_self 3 hv.ne'
  have hpf : d.primeFactors ⊆ {11, 13} := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hle := hsmall p hpp hpd
    have hpX : p ∣ 3 ^ v - 1 := hpd.trans hdvd
    have h2 : p ≠ 2 := by
      rintro rfl
      omega
    have h3 : p ≠ 3 := by
      rintro rfl
      omega
    have h5 : p ≠ 5 := by
      rintro rfl
      have : v % 4 = 1 ∨ v % 4 = 3 := by omega
      rcases this with h | h <;> rw [h] at m5 <;> norm_num at m5 <;> omega
    have h7 : p ≠ 7 := by
      rintro rfl
      have : v % 6 = 1 ∨ v % 6 = 3 ∨ v % 6 = 5 := by omega
      rcases this with h | h | h <;> rw [h] at m7 <;> norm_num at m7 <;> omega
    have h2le := hpp.two_le
    interval_cases p <;> first | (exfalso; omega) | (simp; done) | (exfalso; norm_num at hpp)
  have hfac : d = 11 ^ d.factorization 11 * 13 ^ d.factorization 13 := by
    have h := Nat.factorization_prod_pow_eq_self hd0
    rw [Finsupp.prod_of_support_subset _ (s := {11, 13}) (by rwa [Nat.support_factorization]) _
      (fun _ _ => pow_zero _), Finset.prod_pair (by norm_num)] at h
    exact h.symm
  have h11 : 11 ^ d.factorization 11 ∣ 11 ^ 2 * v := by
    rcases Nat.eq_zero_or_pos (d.factorization 11) with h0 | hpos
    · rw [h0, pow_zero]
      exact one_dvd _
    · have hdvd11 : 11 ^ d.factorization 11 ∣ 3 ^ v - 1 := (Nat.ordProj_dvd d 11).trans hdvd
      have h11X : 11 ∣ 3 ^ v - 1 := (dvd_pow_self 11 hpos.ne').trans hdvd11
      have hv5 : 5 ∣ v := by
        have hm : 3 ^ v % 11 = 1 := by omega
        rw [m11] at hm
        have : v % 5 = 0 ∨ v % 5 = 1 ∨ v % 5 = 2 ∨ v % 5 = 3 ∨ v % 5 = 4 := by omega
        rcases this with h | h | h | h | h <;> rw [h] at hm <;> norm_num at hm
        exact Nat.dvd_of_mod_eq_zero h
      have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
      have hc : padicValNat 11 (3 ^ 5 - 1) = 2 := by
        rw [show (3 : ℕ) ^ 5 - 1 = 11 ^ 2 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      exact lte_bound 11 5 2 v _ (by decide) (by norm_num) hv hv5 (by norm_num) (by norm_num) hc hdvd11
  have h13 : 13 ^ d.factorization 13 ∣ 13 ^ 1 * v := by
    rcases Nat.eq_zero_or_pos (d.factorization 13) with h0 | hpos
    · rw [h0, pow_zero]
      exact one_dvd _
    · have hdvd13 : 13 ^ d.factorization 13 ∣ 3 ^ v - 1 := (Nat.ordProj_dvd d 13).trans hdvd
      have h13X : 13 ∣ 3 ^ v - 1 := (dvd_pow_self 13 hpos.ne').trans hdvd13
      have hv3 : 3 ∣ v := by
        have hm : 3 ^ v % 13 = 1 := by omega
        rw [m13] at hm
        have : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2 := by omega
        rcases this with h | h | h <;> rw [h] at hm <;> norm_num at hm
        exact Nat.dvd_of_mod_eq_zero h
      have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
      have hc : padicValNat 13 (3 ^ 3 - 1) = 1 := by
        rw [show (3 : ℕ) ^ 3 - 1 = 13 ^ 1 * 2 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]
      exact lte_bound 13 3 1 v _ (by decide) (by norm_num) hv hv3 (by norm_num) (by norm_num) hc hdvd13
  refine ⟨d.factorization 11, d.factorization 13, hfac, ?_⟩
  rw [hfac]
  refine Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ (by norm_num)) ?_ ?_
  · exact h11.trans (Nat.mul_dvd_mul_right ⟨13, by norm_num⟩ v)
  · exact h13.trans (Nat.mul_dvd_mul_right ⟨121, by norm_num⟩ v)
