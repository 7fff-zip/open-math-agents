import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H2.R1
-- Shorter proof (the first solve keeps its credit). Credit: @harrisonsmoove
-- Positivity and the balance identity follow from sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod, proved in the merged reduction Erdos1052.erdos_1052.R2.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1.H1 := by
  intro n hn
  obtain ⟨h0, h⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact ⟨h0, (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod h0.ne').symm.trans h⟩
