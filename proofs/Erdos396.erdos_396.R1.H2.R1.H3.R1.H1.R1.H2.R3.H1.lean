import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3
-- Credit: @weed1231
-- p ^ r ≤ 2 (m % p ^ r) ≤ 2 m, so r ≤ log_p (2 m).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3.H1 := by
  intro p m r hp hr hc
  have hm : m % p ^ r ≤ m := Nat.mod_le m (p ^ r)
  have h2 : p ^ r ≤ 2 * m := by omega
  exact Nat.le_log_of_pow_le hp.one_lt h2
