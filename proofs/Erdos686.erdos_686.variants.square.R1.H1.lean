import OMAReductions.R_Erdos686_erdos_686_variants_square_R1

-- Step Erdos686.erdos_686.variants.square.R1.H1: hypothesis H1 of reduction
-- Erdos686.erdos_686.variants.square.R1
-- Credit: @dogaozden

/-!
`(4s + 6)^2 = ((m+1)(m+2)) / ((s+1)(s+2))` with `m = 4s^2 + 12s + 7 = (2s+3)^2 - 2`.
-/

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_square_R1.H1 := by
  intro N _ _ hN
  obtain ⟨s, rfl⟩ := hN
  refine ⟨2, le_refl _, s, 4 * s ^ 2 + 12 * s + 7, by nlinarith, ?_⟩
  simp only [Finset.prod_Icc_succ_top (by norm_num : 1 ≤ 2), Finset.Icc_self,
    Finset.prod_singleton]
  rw [eq_div_iff (by positivity)]
  push_cast
  ring
