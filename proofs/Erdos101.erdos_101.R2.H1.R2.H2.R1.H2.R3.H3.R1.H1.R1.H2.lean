import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1_H1_R1
import Mathlib

-- constant_coefficient_bridge is PetrouilFan's lemma from the parent reduction (PR 73466).
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1_H1_R1.H2 :=
  OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R1_H2_R3_H3_R1_H1_R1.constant_coefficient_bridge
