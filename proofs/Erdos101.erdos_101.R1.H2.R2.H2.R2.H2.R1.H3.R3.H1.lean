import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3
import Mathlib
-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3
-- Credit: @weed1231
-- The bound is the merged lemma pair_bound of reduction Erdos101.erdos_101.R1 (credit: ubuwaits).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3.H1 := by
  intro S D hD
  exact OMA.R_Erdos101_erdos_101_R1.pair_bound hD
