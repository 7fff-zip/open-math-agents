import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H1 := by
  intro n hn hsq
  have hn0 : n ≠ 0 := hn.2.ne'
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push_neg at hsq
  obtain ⟨r,hr,hdvd⟩ := hsq
  have hdiv : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have hrn : r^2 ∣ n := by simpa [sq] using hdvd.trans (Nat.div_dvd_of_dvd hdiv)
  have hr2 : r ≠ 2 := by
    rintro rfl
    apply (pow_succ_padicValNat_not_dvd (p := 2) hn0)
    rw [pow_succ]
    exact Nat.mul_dvd_of_dvd_div hdiv ((dvd_mul_right 2 2).trans hdvd)
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr, (dvd_pow_self r (by norm_num)).trans hrn, hn0⟩, hr2,
    (hr.pow_dvd_iff_le_factorization hn0).mp hrn⟩
