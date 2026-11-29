import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R2.H2.R2
-- Credit: @weed1231
-- Kummer's theorem (Mathlib: Nat.factorization_choose') with n + n = 2 n and the bound
-- b = log_p (2 n) + 1 gives equality.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R2_H2_R2.H1 := by
  intro p n hp
  have hfac : n.centralBinom.factorization p =
      ((Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
        fun i => p ^ i ≤ n % p ^ i + n % p ^ i).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
  rw [hfac]
  simp only [two_mul, le_refl]
