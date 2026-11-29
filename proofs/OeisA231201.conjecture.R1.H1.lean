import OMAReductions.R_OeisA231201_conjecture_R1

-- Step OeisA231201.conjecture.R1.H1: hypothesis H1 of reduction OeisA231201.conjecture.R1
-- Credit: @dogaozden



theorem OMA.solution : OMA.R_OeisA231201_conjecture_R1.H1 := by
  intro n hy0 hN
  unfold OeisA231201.A
  interval_cases n
  · exact ⟨1, 1, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 1, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 3, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 3, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 5, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨4, 3, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 5, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 7, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 9, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 9, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 11, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨6, 7, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 11, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 13, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 15, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 15, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 17, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨4, 15, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 15, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 19, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 21, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨8, 15, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 21, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨4, 21, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 23, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 25, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 27, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 27, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 29, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨4, 27, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 29, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨8, 25, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 29, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 33, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 35, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨10, 27, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 35, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 37, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 39, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 39, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 41, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨6, 37, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨5, 39, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 43, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 45, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨4, 43, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 45, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨4, 45, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨11, 39, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 49, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 51, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨20, 33, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 51, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨4, 51, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨3, 53, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 55, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 57, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨2, 57, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
  · exact ⟨1, 59, (by norm_num), (by norm_num), (by norm_num), (by norm_num)⟩
