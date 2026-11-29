import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1
-- Credit: @weed1231
-- p ^ j <= 2 (n % p ^ j) <= 2 n, so j <= log_p (2 n).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p n j hp hj hc
  have hm : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  have h2 : p ^ j ≤ 2 * n := by omega
  exact Nat.le_log_of_pow_le hp.one_lt h2
