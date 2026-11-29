import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2
/- Adapted from openai/math@3344da5 (Apache-2.0), cylinder trace comparison. -/
open MeasureTheory Laplacian Real Set
open scoped ContDiff ENNReal FourierTransform
noncomputable section
theorem OMA.solution : OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R2.H1 := by
  intro U f δ γ x₀ q M hγ hm hq hp hi hw
  obtain ⟨F,hs,hn,hl,hu⟩ := hw
  have hc : Continuous (fun p => F (γ p)) := hs.continuousOn.comp_continuous hγ hm
  have hcont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun t θ => F (γ (t,θ))) hc 0 (2*π)
  refine ⟨F, ⟨hs,hn⟩, ?_, (hu _).trans (add_le_add hi le_rfl)⟩
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num) ((continuous_const.mul hq).intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  intro t ht
  have inner := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => q t)
    (by positivity : (0:ℝ) ≤ 2*π) (continuous_const.intervalIntegrable _ _)
    ((hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    (fun θ _ => (hp t ht θ).trans (hl _ (hm _)))
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, Pi.mul_apply, Function.comp_apply, id_eq] using inner
