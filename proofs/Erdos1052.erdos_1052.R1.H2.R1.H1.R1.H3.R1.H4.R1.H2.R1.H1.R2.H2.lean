import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R2.H2 := by
  change (354689).Prime ∧ 354689 % 3 = 2 ∧ 354689 ∣ 16 ^ 17 + 1
  norm_num
