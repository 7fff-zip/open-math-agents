import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R2
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R4.H2.R2.H1
-- Credit: @weed1231
-- Reuses weed1231's integer-box cardinality proof from PR 67017 on a distinct parent.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R4_H2_R2.H1 := by
  intro n N
  simp [Fintype.card_piFinset, Int.card_Ico]
