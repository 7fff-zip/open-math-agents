import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H2_R2.H1 := by
  refine ⟨0, fun n hn hs he16 _ _ _ _ _ _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := hn.2.ne'
  have hz : Nat.Prime 19 := by norm_num
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 19 → n.factorization r = 1 := by
    intro r hr hr2 hr19
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr19 ((hs r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 19 ∣ n := (dvd_pow_self 19 (by norm_num : 2 ≠ 0)).trans ((hs 19).mpr rfl).2.2
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩) (by norm_num) hsimple
  obtain ⟨_, _, _, _, _, hsq, kroot, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hlift : 1 + 19 ^ 16 ∣ 1 + 19 ^ n.factorization 19 := one_add_pow_dvd_of_odd_mul he16
  have h97 : 97 ∣ 1 + 19 ^ 16 := by norm_num
  have h97P := kroot 97 (by norm_num) (by norm_num) (by simp) (h97.trans hlift)
  exact hsq 7 (by norm_num) (by norm_num) (by simp) 97 h97P (by norm_num)
