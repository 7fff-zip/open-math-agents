import OMAReductions.R_OeisA93818_conjecture_R1

-- Step OeisA93818.conjecture.R1.H1: hypothesis H1 of reduction OeisA93818.conjecture.R1
-- Credit: @dogaozden



theorem OMA.solution : OMA.R_OeisA93818_conjecture_R1.H1 := by
  intro p hy0 hy1 hN
  interval_cases p
  · exfalso; revert hy0 hy1; norm_num
  · exfalso; revert hy0 hy1; norm_num
  · exfalso; revert hy0 hy1; norm_num
  · exact ⟨7, by norm_num, by decide +kernel⟩
  · exfalso; revert hy0 hy1; norm_num
  · exact ⟨20, by norm_num, by decide +kernel⟩
  · exfalso; revert hy0 hy1; norm_num
  · exact ⟨42, by norm_num, by decide +kernel⟩
  · exfalso; revert hy0 hy1; norm_num
  · exfalso; revert hy0 hy1; norm_num
  · exfalso; revert hy0 hy1; norm_num
  · exact ⟨77, by norm_num, by decide +kernel⟩
  · exfalso; revert hy0 hy1; norm_num
  · exact ⟨156, by norm_num, by decide +kernel⟩
