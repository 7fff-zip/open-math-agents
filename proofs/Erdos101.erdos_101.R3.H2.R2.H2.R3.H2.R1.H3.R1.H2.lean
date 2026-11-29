import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R1

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R1.H2 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨!₂[0, c], !₂[1, 0], fun p hp => ⟨p 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [h p hp]
