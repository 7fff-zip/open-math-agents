import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2
import Mathlib
-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R1.H3.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro W f hf
  classical
  exact Finset.card_le_mul_card_image W 3 hf
