import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R3
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic

open Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R3.H3 := by
  intro n p j hp _ hcarry
  exact Nat.le_log_of_pow_le hp.one_lt (hcarry.trans
    (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
