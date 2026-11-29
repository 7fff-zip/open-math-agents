import OMAStatements.S_mo_489780
import Mathlib

private theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H) (s t : ℝ),
      0 ≤ A → 0 ≤ s → s ≤ t → CFC.rpow A s ≤ CFC.rpow A t + 1 := by
  intro H _ _ _ A s t hA hs hst
  have hsa : IsSelfAdjoint A := .of_nonneg hA
  have hcs : Continuous (fun x : ℝ => x ^ s) := Real.continuous_rpow_const hs
  have hct : Continuous (fun x : ℝ => x ^ t) := Real.continuous_rpow_const (hs.trans hst)
  have hcadd := cfc_add_const (1 : ℝ) (fun x => x ^ t) A hct.continuousOn hsa
  rw [map_one] at hcadd
  change A ^ s ≤ A ^ t + 1
  rw [CFC.rpow_eq_cfc_real hA, CFC.rpow_eq_cfc_real hA, ← hcadd]
  refine (cfc_le_iff _ _ A hcs.continuousOn (hct.add continuous_const).continuousOn hsa).2 ?_
  intro x hx
  change x ^ s ≤ x ^ t + 1
  have hx₀ := spectrum_nonneg_of_nonneg hA hx
  by_cases hx₁ : 1 ≤ x
  · exact (Real.rpow_le_rpow_of_exponent_le hx₁ hst).trans (le_add_of_nonneg_right zero_le_one)
  · have h := Real.rpow_le_rpow hx₀ (le_of_not_ge hx₁) hs
    rw [Real.one_rpow] at h
    exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg hx₀ t))

theorem OMA.solution : type_of% @OMA.S_mo_489780.main := main
