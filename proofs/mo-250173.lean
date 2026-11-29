import OMAStatements.S_mo_250173
import Mathlib

namespace OMA.P250173

open MeasureTheory Set OMA.S_mo_250173

abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- The measurable equivalence between ℝ and R^1. -/
noncomputable def Ψ : ℝ ≃ᵐ E1 :=
  (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))

lemma Ψ_mp : MeasurePreserving Ψ volume volume :=
  (PiLp.volume_preserving_toLp (Fin 1)).comp
    ((volume_preserving_funUnique (Fin 1) ℝ).symm _)

lemma Ψ_symm_mp : MeasurePreserving Ψ.symm volume volume := Ψ_mp.symm _

lemma Ψ_symm_apply (y : E1) : Ψ.symm y = y 0 := rfl

lemma Ψ_apply (t : ℝ) : Ψ t 0 = t := rfl

lemma norm_sq_E1 (z : E1) : ‖z‖ ^ 2 = (z 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp

/-- The bump function phi(z) = smoothTransition (2 - ‖z‖^2). -/
noncomputable def bump (z : E1) : ℝ := Real.smoothTransition (2 - ‖z‖ ^ 2)

lemma bump_smooth : ContDiff ℝ (⊤ : ℕ∞) bump :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma bump_cs : HasCompactSupport bump := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E1) 2) ?_
  intro z hz
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith

noncomputable def φ0 : SchwartzMap E1 ℝ := bump_cs.toSchwartzMap bump_smooth

lemma φ0_apply (z : E1) : φ0 z = bump z := rfl

/-- The indicator function of [0,1] on R^1. -/
noncomputable def f0 (y : E1) : ℝ := (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (Ψ.symm y)

lemma f0_int : Integrable f0 := by
  have h : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  exact (Ψ_symm_mp.integrable_comp_emb Ψ.symm.measurableEmbedding).2 h

lemma f0_integral : ∫ y, f0 y = 1 := by
  have := Ψ_symm_mp.integral_comp' (g := (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)))
  show ∫ y, (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) (Ψ.symm y) = 1
  rw [this, integral_indicator_const _ measurableSet_Icc]
  simp

/-- The key lower bound: at x = Ψ s with s >= 1 and epsilon = s, the convolution is 1/s. -/
lemma conv_eq (s : ℝ) (hs : 1 ≤ s) : conv f0 (dilate φ0 s) (Ψ s) = s⁻¹ := by
  have hs0 : 0 < s := by linarith
  have key : ∀ y, f0 y * dilate φ0 s (Ψ s - y) = s⁻¹ * f0 y := by
    intro y
    unfold f0 dilate
    by_cases hy : Ψ.symm y ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hy, φ0_apply, bump, Real.smoothTransition.one_of_one_le]
      · ring
      · rw [norm_sq_E1]
        rw [Ψ_symm_apply] at hy
        have h1 : (s⁻¹ • (Ψ s - y)) 0 = s⁻¹ * (s - y 0) := by
          simp [Ψ_apply]
        rw [h1]
        have h2 : 0 ≤ s⁻¹ * (s - y 0) := by
          apply mul_nonneg (inv_nonneg.2 hs0.le); linarith [hy.2]
        have h3 : s⁻¹ * (s - y 0) ≤ 1 := by
          rw [inv_mul_le_iff₀ hs0]; linarith [hy.1]
        nlinarith
    · rw [indicator_of_notMem hy]; ring
  unfold conv
  simp_rw [key]
  rw [integral_const_mul, f0_integral, mul_one]

lemma maxConv_ge (s : ℝ) (hs : 1 ≤ s) :
    ENNReal.ofReal s⁻¹ ≤ maxConv f0 φ0 (Ψ s) := by
  have hs0 : 0 < s := by linarith
  unfold maxConv
  refine le_trans ?_ (le_iSup _ s)
  refine le_trans ?_ (le_iSup _ hs0)
  rw [conv_eq s hs, abs_of_pos (inv_pos.2 hs0)]

lemma lintegral_inv_top : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹ = ⊤ := by
  by_contra h
  apply not_integrableOn_Ioi_inv (a := (1 : ℝ))
  refine ⟨(measurable_inv.aestronglyMeasurable), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal]
  · exact lt_top_iff_ne_top.2 h
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact inv_nonneg.2 (le_of_lt (lt_trans zero_lt_one ht))

end OMA.P250173

open MeasureTheory Set OMA.S_mo_250173 OMA.P250173 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250173.main) := by
  intro h
  have hlt := h 1 f0 f0_int φ0 (fun x => by rw [φ0_apply]; exact Real.smoothTransition.nonneg _)
    (fun x y hxy => by rw [φ0_apply, φ0_apply, bump, bump, hxy])
    (fun x y hxy => by
      rw [φ0_apply, φ0_apply, bump, bump]
      apply Real.smoothTransition.monotone
      have := pow_le_pow_left₀ (norm_nonneg x) hxy 2
      linarith)
  have heq : ∫⁻ x, maxConv f0 φ0 x = ∫⁻ t, maxConv f0 φ0 (Ψ t) :=
    (Ψ_mp.lintegral_comp_emb Ψ.measurableEmbedding _).symm
  have hge : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal t⁻¹ ≤ ∫⁻ t, maxConv f0 φ0 (Ψ t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht]; exact maxConv_ge t (le_of_lt ht)
    · rw [indicator_of_notMem ht]; exact zero_le
  rw [lintegral_inv_top, ← heq] at hge
  exact absurd (top_le_iff.1 hge) (ne_of_lt hlt)
