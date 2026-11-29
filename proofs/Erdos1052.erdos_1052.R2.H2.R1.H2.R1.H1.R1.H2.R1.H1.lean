import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- H1_holds is Utkarsh Singh's (usjpin) lemma from the parent reduction (PR 71971),
-- proved there via its lemmas gap and no_exact.
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1 :=
  OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R1.H1_holds
