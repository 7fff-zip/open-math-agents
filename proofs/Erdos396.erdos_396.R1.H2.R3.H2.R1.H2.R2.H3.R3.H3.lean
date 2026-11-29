import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R2_H3_R3.H3 := by
  intro n p j hp hn hj
  apply Nat.le_log_of_pow_le hp.one_lt
  have := Nat.mod_le n (p ^ j)
  omega
