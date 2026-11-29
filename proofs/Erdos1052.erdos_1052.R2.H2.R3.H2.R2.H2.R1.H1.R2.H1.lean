import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R2
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2_H1

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H1
  intro p e hp hp2 hcase
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hsq : p ^ 2 % 4 = 1 := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h <;> rw [Nat.pow_mod, h]
  have h1 : p ^ e % 4 = 1 := by
    rcases hcase with ⟨k, rfl⟩ | h4
    · rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow] <;> norm_num
    · rw [Nat.pow_mod, h4, one_pow] <;> norm_num
  have hne : 1 + p ^ e ≠ 0 := by omega
  have hle : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp
      (Nat.dvd_of_mod_eq_zero (show (1 + p ^ e) % 2 = 0 by omega))
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := by
    intro h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h
    have hm := Nat.mod_eq_zero_of_dvd hd
    norm_num at hm
    omega
  omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2_H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2.H1 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R2_H1.leaf
