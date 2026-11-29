import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R3.H3.R1
-- Credit: @weed1231
-- Take r = 0.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R3_H3_R1.H1 := by
  intro n p i h hp
  exact ⟨0, by rw [pow_zero, Nat.div_one, h]; exact hp⟩
