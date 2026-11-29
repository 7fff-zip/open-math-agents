import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc heq
  have hz : c • (b - a) = 0 := by simpa [← add_assoc] using congrArg (fun v => -a + v) heq
  exact hab ((sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left hc)).symm)
