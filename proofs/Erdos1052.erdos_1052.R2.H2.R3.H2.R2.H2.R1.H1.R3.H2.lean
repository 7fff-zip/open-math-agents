import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H2

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H2
  intro n hn hprod
  have h2 : 2 ^ (n.primeFactors.erase 2).card ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp' := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hp'.2
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two hp'.1)
    have hm : p ^ n.factorization p % 2 = 1 := by (rw [Nat.pow_mod, hodd, one_pow]) <;> norm_num
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have hfac := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 2 * n ≠ 0)).mp (h2.trans h3)
  rw [Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at hfac
  omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H2 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3_H2.leaf
