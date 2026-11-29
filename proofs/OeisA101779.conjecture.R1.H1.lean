import OMAReductions.R_OeisA101779_conjecture_R1

-- Step OeisA101779.conjecture.R1.H1: hypothesis H1 of reduction OeisA101779.conjecture.R1
-- Credit: @dogaozden



theorem OMA.solution : OMA.R_OeisA101779_conjecture_R1.H1 := by
  intro n hy0 hN
  interval_cases n
  · exact ⟨2, by unfold OeisA101779.Ak; intro i hi1 hi2; interval_cases i <;> norm_num⟩
  · exact ⟨2, by unfold OeisA101779.Ak; intro i hi1 hi2; interval_cases i <;> norm_num⟩
  · exact ⟨3, by unfold OeisA101779.Ak; intro i hi1 hi2; interval_cases i <;> norm_num⟩
  · exact ⟨5, by unfold OeisA101779.Ak; intro i hi1 hi2; interval_cases i <;> norm_num⟩
  · exact ⟨5, by unfold OeisA101779.Ak; intro i hi1 hi2; interval_cases i <;> norm_num⟩
  · exact ⟨154769, by unfold OeisA101779.Ak; intro i hi1 hi2; interval_cases i <;> norm_num⟩
