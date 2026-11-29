import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R2.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R2.H1 := by
  intro p e hp hp2 he
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p ^ e % 4 = 1 := by
    rcases he with ⟨k, rfl⟩ | h1
    · have hsq : p ^ 2 % 4 = 1 := by
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> rw [Nat.pow_mod, h]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow] <;> norm_num
    · rw [Nat.pow_mod, h1, one_pow] <;> norm_num
  set x := 1 + p ^ e with hx
  have hx2 : x = 2 * (x / 2) := by omega
  have hodd2 : ¬ 2 ∣ x / 2 := by omega
  rw [hx2, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self, Nat.factorization_eq_zero_of_not_dvd hodd2]

