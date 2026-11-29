import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R3.H3: hypothesis H3 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R3.H3.R3
-- Credit: @sarrazola
-- p ^ j ≤ 2 * (n % p ^ j) ≤ 2 * n, so j ≤ Nat.log p (2 * n) since p > 1.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R3_H3_R3.H3 := by
  intro n p j hp _ h
  have hle : p ^ j ≤ 2 * n := le_trans h (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j)))
  exact Nat.le_log_of_pow_le hp.one_lt hle
