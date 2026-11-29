import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H3.R2
-- Credit: @weed1231
-- p ^ a <= 2 (n % p ^ a) <= n + n, so a <= log_p (n + n).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R2.H1 := by
  intro p n a hp ha hc
  have := Nat.mod_le n (p ^ a)
  exact Nat.le_log_of_pow_le hp.one_lt (by omega)
