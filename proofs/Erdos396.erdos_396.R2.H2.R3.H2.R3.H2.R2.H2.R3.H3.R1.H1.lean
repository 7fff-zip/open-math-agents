import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R2.H2.R3.H3.R1
-- Credit: @weed1231
-- pow_succ and Nat.div_div_eq_div_mul.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R2_H2_R3_H3_R1.H1 := by
  intro n p r
  rw [pow_succ', Nat.div_div_eq_div_mul]
