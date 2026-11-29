import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2
import Mathlib
-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R2
-- Credit: @weed1231
-- The bound is the merged lemma pair_bound of reduction Erdos101.erdos_101.R1 (credit: ubuwaits).

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro S D hD
  exact OMA.R_Erdos101_erdos_101_R1.pair_bound hD
