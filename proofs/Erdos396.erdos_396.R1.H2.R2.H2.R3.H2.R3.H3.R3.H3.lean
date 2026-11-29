import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3
open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H3 := by
  intro n p j hp _ h
  have hle : p ^ j ≤ 2 * n := le_trans h (by have := Nat.mod_le n (p ^ j); omega)
  exact Nat.le_log_of_pow_le hp.one_lt hle
