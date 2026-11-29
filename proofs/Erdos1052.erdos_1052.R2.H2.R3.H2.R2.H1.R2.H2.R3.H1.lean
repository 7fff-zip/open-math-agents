import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_m3 (p e : ℕ) (h : p % 3 = 2 ∧ Odd e) : 3 ∣ 1 + p ^ e := by
  obtain ⟨h2, s, rfl⟩ := h
  have h4 : 4 ^ s % 3 = 1 := by (rw [Nat.pow_mod]) <;> norm_num
  have hm : p ^ (2 * s + 1) % 3 = 2 := by
    rw [Nat.pow_mod, h2, pow_succ, pow_mul]
    norm_num
    omega
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H1
  intro P e
  have hdvd1 : 3 ^ (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ∣
      ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => od_m3 p (e p) (Finset.mem_filter.mp hp).2)
  have hdvd2 : ∏ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p) ∣
      ∏ p ∈ P, (1 + p ^ e p) := Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have hne : ∏ p ∈ P, (1 + p ^ e p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mp (hdvd1.trans hdvd2)

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R3_H1.leaf
