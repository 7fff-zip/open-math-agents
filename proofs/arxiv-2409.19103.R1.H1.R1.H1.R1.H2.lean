import OMAReductions.R_arxiv_2409_19103_R1_H1_R1_H1_R1

namespace OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1

namespace Proof_H2

open Set Function Metric Bornology Filter MeasureTheory Complex
open scoped Topology

private lemma det_toSpanSingleton_real (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]

private lemma lintegral_complex_polar (F : ℂ → ENNReal) :
    ∫⁻ z : ℂ, F z =
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * F ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← hmp.lintegral_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding F]
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target]
  refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => ?_)
  simp only [smul_eq_mul, polarCoord_symm_apply]
  congr 2
  apply Complex.ext <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private lemma norm_ofReal_mul_exp_I {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    ‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = ρ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma arg_ofReal_mul_exp_I {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).arg = θ := by
  rw [Complex.arg_real_mul _ hρ, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨hθ.1, by linarith [hθ.2]⟩

private lemma annulus_measurable_image {f : ℂ → ℂ} {R r M : ℝ}
    (hRr : R < r) (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ) :
    MeasurableSet (f '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}) := by
  let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}
  let C : ℕ → Set ℂ := fun k =>
    {z : ℂ | r + 1 / ((k : ℝ) + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ M - 1 / ((k : ℝ) + 1)}
  have hA_eq : A = ⋃ k : ℕ, C k := by
    ext z
    simp only [A, C, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨hrz, hzM⟩
      have hmin : 0 < min (‖z‖ - r) (M - ‖z‖) := lt_min (by linarith) (by linarith)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hmin
      refine ⟨k, ?_, ?_⟩
      · have := lt_of_lt_of_le hk (min_le_left _ _)
        linarith
      · have := lt_of_lt_of_le hk (min_le_right _ _)
        linarith
    · rintro ⟨k, h1, h2⟩
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
  change MeasurableSet (f '' A)
  rw [hA_eq, image_iUnion]
  refine MeasurableSet.iUnion fun k => ?_
  have hclosed : IsClosed (C k) :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hbdd : IsBounded (C k) :=
    (isBounded_closedBall (x := (0 : ℂ)) (r := M)).subset (fun z hz => by
      simp only [mem_closedBall_zero_iff]
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [hz.2])
  have hcomp : IsCompact (C k) := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hsub : C k ⊆ (closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hz.1]
  exact (hcomp.image_of_continuousOn (hf_diff.continuousOn.mono hsub)).isClosed.measurableSet

private lemma inv_mem_compl_closedBall {R : ℝ} (hR : 0 < R) {w : ℂ}
    (hw0 : w ≠ 0) (hw : w ∈ ball (0 : ℂ) R⁻¹) :
    w⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := by
  simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hw_lt : ‖w‖ < R⁻¹ := by simpa [mem_ball_zero_iff] using hw
  exact (lt_inv_comm₀ hR hw_pos).mpr hw_lt

private lemma g_differentiableOn {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hf_asymp : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹)) :
    DifferentiableOn ℂ (fun w : ℂ => if w = 0 then 0 else f w⁻¹ - w⁻¹) (ball (0 : ℂ) R⁻¹) := by
  let g : ℂ → ℂ := fun w => if w = 0 then 0 else f w⁻¹ - w⁻¹
  have hball_nhds : ball (0 : ℂ) R⁻¹ ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hR))
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball_nhds]
  constructor
  · intro w hw
    have hw0 : w ≠ 0 := by simpa using hw.2
    have hwinv : w⁻¹ ∈ (closedBall (0 : ℂ) R)ᶜ := inv_mem_compl_closedBall hR hw0 hw.1
    have hdiff_inv : DifferentiableAt ℂ (fun u : ℂ => f u⁻¹ - u⁻¹) w := by
      have hf' : DifferentiableAt ℂ f w⁻¹ :=
        hf_diff.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds hwinv)
      exact (hf'.comp w (differentiableAt_inv hw0)).sub (differentiableAt_inv hw0)
    have hev : g =ᶠ[𝓝 w] fun u : ℂ => f u⁻¹ - u⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw0] with u hu
      simp only [g, if_neg hu]
    exact (hdiff_inv.congr_of_eventuallyEq hev).differentiableWithinAt
  · change ContinuousAt g 0
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨C, hC_ev⟩ := hf_asymp.bound
    obtain ⟨M₀, _, hM₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hC_ev
    set C' : ℝ := max C 1
    have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    set δ : ℝ := min (ε / C') (1 / (max M₀ 0 + 1))
    have hδ_pos : 0 < δ := lt_min (div_pos hε hC'_pos) (by positivity)
    refine ⟨δ, hδ_pos, fun w hw => ?_⟩
    simp only [dist_eq_norm, g, if_pos rfl, sub_zero]
    by_cases hw0 : w = 0
    · simpa [hw0] using hε
    · rw [if_neg hw0]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hw_lt : ‖w‖ < δ := by simpa [dist_eq_norm] using hw
      have hw_lt1 : ‖w‖ < 1 / (max M₀ 0 + 1) := lt_of_lt_of_le hw_lt (min_le_right _ _)
      have hwinv_gt : M₀ < ‖w⁻¹‖ := by
        rw [norm_inv]
        have hpos1 : 0 < max M₀ 0 + 1 := by positivity
        have h1 : max M₀ 0 + 1 < ‖w‖⁻¹ := by
          rw [lt_inv_comm₀ hpos1 hw_pos]
          simpa [one_div] using hw_lt1
        linarith [le_max_left M₀ 0]
      have hbound : ‖f w⁻¹ - w⁻¹‖ ≤ C * ‖(w⁻¹)⁻¹‖ :=
        hM₀ (by simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hwinv_gt)
      rw [inv_inv] at hbound
      have hw_lt2 : ‖w‖ < ε / C' := lt_of_lt_of_le hw_lt (min_le_left _ _)
      have hC_le : C ≤ C' := le_max_left C 1
      calc ‖f w⁻¹ - w⁻¹‖ ≤ C * ‖w‖ := hbound
        _ ≤ C' * ‖w‖ := mul_le_mul_of_nonneg_right hC_le (le_of_lt hw_pos)
        _ < C' * (ε / C') := mul_lt_mul_of_pos_left hw_lt2 hC'_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt hC'_pos)

private lemma circle_mean_deriv_f {f g : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹) :
    ∫ θ in (-Real.pi)..Real.pi, deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) := by
  have hρ : 0 < ρ := lt_trans hR hRρ
  set s : ℝ := ρ⁻¹
  have hs_pos : 0 < s := inv_pos.mpr hρ
  have hs_lt : s < R⁻¹ := inv_strictAnti₀ hR hRρ
  let ψ : ℂ → ℂ := fun w => 1 - w ^ 2 * deriv g w
  have hψ_diff : DifferentiableOn ℂ ψ (ball (0 : ℂ) R⁻¹) := by
    have hdg : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) R⁻¹) := hg_diff.deriv isOpen_ball
    exact (differentiableOn_const 1).sub ((differentiableOn_id.pow 2).mul hdg)
  have hsub_closed : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) R⁻¹ := by
    intro w hw
    simp only [mem_closedBall_zero_iff] at hw
    simp only [mem_ball_zero_iff]
    exact lt_of_le_of_lt hw hs_lt
  have hsub_open : ball (0 : ℂ) s ⊆ ball (0 : ℂ) R⁻¹ :=
    Subset.trans ball_subset_closedBall hsub_closed
  have hci := Complex.circleIntegral_div_sub_of_differentiable_on_off_countable
    (c := (0 : ℂ)) (w := (0 : ℂ)) (R := s) (s := ∅)
    countable_empty (mem_ball_self hs_pos)
    (hψ_diff.continuousOn.mono hsub_closed)
    (fun w hw => hψ_diff.differentiableAt (isOpen_ball.mem_nhds (hsub_open hw.1)))
  have hψ0 : ψ 0 = 1 := by simp [ψ]
  rw [hψ0, mul_one] at hci
  have hci_eq : ∮ z in C((0 : ℂ), s), ψ z / (z - 0) =
      Complex.I * ∫ t in (0 : ℝ)..(2 * Real.pi), ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [deriv_circleMap, smul_eq_mul, sub_zero]
    have hcm_eq : circleMap (0 : ℂ) s t = (s : ℂ) * Complex.exp ((t : ℂ) * Complex.I) := by
      simp [circleMap]
    have hcm_ne : circleMap (0 : ℂ) s t ≠ 0 := by
      rw [hcm_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)) (Complex.exp_ne_zero _)
    rw [hcm_eq] at hcm_ne ⊢
    field_simp [hcm_ne, Complex.ofReal_ne_zero.mpr (ne_of_gt hs_pos)]
  rw [hci_eq] at hci
  have hint_0_2pi : ∫ t in (0 : ℝ)..(2 * Real.pi),
      ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = (2 * Real.pi : ℂ) := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    rw [hci]
    ring
  have hper : Function.Periodic (fun t : ℝ => ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (2 * Real.pi) := by
    intro t
    have hexp : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hexp]
  have hint_sym : ∫ t in (-Real.pi)..Real.pi,
      ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) = (2 * Real.pi : ℂ) := by
    have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h3 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [h2, h3, hint_0_2pi] at h1
    exact h1
  have hint_neg : ∫ θ in (-Real.pi)..Real.pi,
      ψ ((s : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) = (2 * Real.pi : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t : ℝ => ψ ((s : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
      (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg] at hcomp
    rw [hcomp, hint_sym]
  rw [← hint_neg]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  set z : ℂ := (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = ρ := norm_ofReal_mul_exp_I hρ θ
  have hz_ne : z ≠ 0 := by
    rw [← norm_ne_zero_iff, hz_norm]
    exact ne_of_gt hρ
  have hz_inv : z⁻¹ = (s : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    simp only [z, s, mul_inv, Complex.ofReal_inv, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
  have hwinv : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
    simp only [mem_ball_zero_iff, norm_inv, hz_norm]
    exact hs_lt
  have hdg : HasDerivAt g (deriv g z⁻¹) z⁻¹ :=
    (hg_diff.differentiableAt (isOpen_ball.mem_nhds hwinv)).hasDerivAt
  have hd_comp : HasDerivAt (fun u : ℂ => u + g u⁻¹) (1 + deriv g z⁻¹ * -(z ^ 2)⁻¹) z :=
    (hasDerivAt_id z).add (hdg.comp z (hasDerivAt_inv hz_ne))
  have hev : f =ᶠ[𝓝 z] fun u : ℂ => u + g u⁻¹ := by
    have hopen : IsOpen {u : ℂ | R < ‖u‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (by simpa [hz_norm] using hRρ)] with u hu
    exact hfg u hu
  have hdf : HasDerivAt f (1 + deriv g z⁻¹ * -(z ^ 2)⁻¹) z := hd_comp.congr_of_eventuallyEq hev
  rw [hdf.deriv]
  simp only [ψ, hz_inv]
  rw [← hz_inv]
  ring

private lemma circle_sq_deriv_ge {f g : ℂ → ℂ} {R ρ : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹) :
    ENNReal.ofReal (2 * Real.pi) ≤
      ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (‖deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
  have hρ : 0 < ρ := lt_trans hR hRρ
  let φ : ℝ → ℂ := fun θ => deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hφ_cont : Continuous φ := by
    have hdf_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) R)ᶜ :=
      (hf_diff.deriv isClosed_closedBall.isOpen_compl).continuousOn
    refine hdf_cont.comp_continuous (by fun_prop) (fun θ => ?_)
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_ofReal_mul_exp_I hρ θ]
    exact hRρ
  have hnorm_int : IntegrableOn (fun θ => ‖φ θ‖ ^ 2) (Ioo (-Real.pi) Real.pi) :=
    (((continuous_norm.comp hφ_cont).pow 2).continuousOn.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hlhs : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖φ θ‖ ^ 2) =
      ENNReal.ofReal (∫ θ in (-Real.pi)..Real.pi, ‖φ θ‖ ^ 2) := by
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hnorm_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    congr 1
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hlhs]
  apply ENNReal.ofReal_le_ofReal
  have hre_int : IntervalIntegrable (fun θ => (φ θ).re) volume (-Real.pi) Real.pi :=
    (Complex.continuous_re.comp hφ_cont).intervalIntegrable _ _
  have hsq_int : IntervalIntegrable (fun θ => ‖φ θ‖ ^ 2) volume (-Real.pi) Real.pi :=
    ((continuous_norm.comp hφ_cont).pow 2).intervalIntegrable _ _
  have hmono : ∫ θ in (-Real.pi)..Real.pi, (2 * (φ θ).re - 1) ≤
      ∫ θ in (-Real.pi)..Real.pi, ‖φ θ‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((hre_int.const_mul 2).sub intervalIntegrable_const) hsq_int (fun θ _ => ?_)
    have hns : ‖φ θ‖ ^ 2 = (φ θ).re ^ 2 + (φ θ).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith [sq_nonneg ((φ θ).re - 1), sq_nonneg (φ θ).im]
  have hre_val : ∫ θ in (-Real.pi)..Real.pi, (φ θ).re = 2 * Real.pi := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      (hφ_cont.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)
    have hmean := circle_mean_deriv_f hR hRρ hg_diff hfg
    simpa [Complex.reCLM_apply, φ, hmean] using hcomm
  have hlin : ∫ θ in (-Real.pi)..Real.pi, (2 * (φ θ).re - 1) = 2 * Real.pi := by
    rw [intervalIntegral.integral_sub (hre_int.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, hre_val, intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith

private lemma volume_image_annulus_ge {f g : ℂ → ℂ} {R r M : ℝ}
    (hR : 0 < R) (hRr : R < r) (hrM : r < M)
    (hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) R)ᶜ)
    (hf_inj : InjOn f (closedBall (0 : ℂ) R)ᶜ)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹) :
    ENNReal.ofReal (Real.pi * (M ^ 2 - r ^ 2)) ≤
      volume (f '' {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}) := by
  let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ (closedBall (0 : ℂ) R)ᶜ := by
    intro z hz
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
    linarith [hz.1]
  have hcov := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) (s := A) (f := f)
    (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)).restrictScalars ℝ)
    hA_open.measurableSet
    (fun z hz =>
      ((hf_diff.differentiableAt (isClosed_closedBall.isOpen_compl.mem_nhds (hA_sub hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (hf_inj.mono hA_sub) (fun _ => 1)
  have hvol_eq : volume (f '' A) =
      ∫⁻ z in A, ENNReal.ofReal (‖deriv f z‖ ^ 2) := by
    have h1 : ∫⁻ x in f '' A, (1 : ENNReal) = volume (f '' A) := by simp
    rw [← h1, hcov]
    refine setLIntegral_congr_fun hA_open.measurableSet (fun z _ => ?_)
    rw [det_toSpanSingleton_real, abs_of_nonneg (sq_nonneg _), mul_one]
  rw [hvol_eq, ← lintegral_indicator hA_open.measurableSet, lintegral_complex_polar]
  have hS_sub : Ioo r M ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
    Set.prod_mono (fun ρ hρ => lt_trans (lt_trans hR hRr) hρ.1) Subset.rfl
  have hstep1 :
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * A.indicator (fun z => ENNReal.ofReal (‖deriv f z‖ ^ 2))
          ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
      ∫⁻ p : ℝ × ℝ in Ioo r M ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 *
          ENNReal.ofReal (‖deriv f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2) := by
    rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ Ioo r M ×ˢ Ioo (-Real.pi) Real.pi
    · have hp' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := hS_sub hp
      have hρ : 0 < p.1 := lt_trans (lt_trans hR hRr) hp.1.1
      have hmem : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ A := by
        simp only [A, mem_ofPred_eq, norm_ofReal_mul_exp_I hρ p.2]
        exact hp.1
      simp only [indicator_of_mem hp, indicator_of_mem hp', indicator_of_mem hmem]
    · rw [indicator_of_notMem hp]
      by_cases hp' : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
      · rw [indicator_of_mem hp']
        have hnotA : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∉ A := by
          intro hmem
          apply hp
          simp only [A, mem_ofPred_eq, norm_ofReal_mul_exp_I hp'.1 p.2] at hmem
          exact ⟨hmem, hp'.2⟩
        simp only [indicator_of_notMem hnotA, mul_zero]
      · rw [indicator_of_notMem hp']
  rw [hstep1]
  have hae_prod : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 *
        ENNReal.ofReal (‖deriv f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2))
      ((volume.prod volume).restrict (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have hdf_cont : ContinuousOn (deriv f) (closedBall (0 : ℂ) R)ᶜ :=
      (hf_diff.deriv isClosed_closedBall.isOpen_compl).continuousOn
    have hmap : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) := by
      fun_prop
    have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi) (closedBall (0 : ℂ) R)ᶜ := by
      intro p hp
      have hρ : 0 < p.1 := lt_trans (lt_trans hR hRr) hp.1.1
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_ofReal_mul_exp_I hρ p.2]
      exact lt_trans hRr hp.1.1
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1)
        (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi) :=
      (ENNReal.continuous_ofReal.comp continuous_fst).continuousOn
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ => ENNReal.ofReal (‖deriv f ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))‖ ^ 2))
        (Ioo r M ×ˢ Ioo (-Real.pi) Real.pi) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((continuous_norm.comp_continuousOn (hdf_cont.comp hmap.continuousOn hmaps)).pow 2))
    exact (h1.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo)).mul
      (h2.aemeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
  rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod _ hae_prod]
  have hradial :
      ∫⁻ ρ in Ioo r M, ENNReal.ofReal (2 * Real.pi * ρ) ≤
      ∫⁻ ρ in Ioo r M, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ρ * ENNReal.ofReal (‖deriv f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (Filter.Eventually.of_forall fun ρ hρ => ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hρ_pos : 0 < ρ := lt_trans (lt_trans hR hRr) hρ.1
    have h2pi : ENNReal.ofReal (2 * Real.pi * ρ) = ENNReal.ofReal ρ * ENNReal.ofReal (2 * Real.pi) := by
      rw [← ENNReal.ofReal_mul (le_of_lt hρ_pos)]
      congr 1; ring
    rw [h2pi]
    exact mul_le_mul' le_rfl (circle_sq_deriv_ge hR (lt_trans hRr hρ.1) hf_diff hg_diff hfg)
  refine le_trans ?_ hradial
  have hint_rad : IntegrableOn (fun ρ : ℝ => 2 * Real.pi * ρ) (Ioo r M) :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc (μ := volume)).mono_set
      Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_rad
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
      have hρ_pos : 0 < ρ := lt_trans (lt_trans hR hRr) hρ.1
      positivity)]
  have hval : ∫ ρ in Ioo r M, 2 * Real.pi * ρ = Real.pi * (M ^ 2 - r ^ 2) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (le_of_lt hrM)]
    have hd : ∀ ρ ∈ uIcc r M, HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (2 * Real.pi * ρ) ρ := by
      intro ρ _
      have h1 : HasDerivAt (fun t : ℝ => Real.pi * t ^ 2) (Real.pi * (((2 : ℕ) : ℝ) * ρ ^ (2 - 1))) ρ :=
        (hasDerivAt_pow 2 ρ).const_mul Real.pi
      have hval' : Real.pi * (((2 : ℕ) : ℝ) * ρ ^ (2 - 1)) = 2 * Real.pi * ρ := by
        norm_num
        ring
      rwa [hval'] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_id).intervalIntegrable r M)]
    ring
  rw [hval]

private lemma g_local_bounds {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹)) (hg0 : g 0 = 0) :
    ∃ δ C₁ C₂ : ℝ, 0 < δ ∧ δ < R⁻¹ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv g w‖ ≤ C₁) ∧
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖g w‖ ≤ C₁ * ‖w‖) ∧
      (∀ w ∈ closedBall (0 : ℂ) δ, ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ ^ 2) := by
  set δ : ℝ := R⁻¹ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < R⁻¹ := half_lt_self (inv_pos.mpr hR)
  have hsub : closedBall (0 : ℂ) δ ⊆ ball (0 : ℂ) R⁻¹ := by
    intro w hw
    simp only [mem_closedBall_zero_iff] at hw
    simp only [mem_ball_zero_iff]
    exact lt_of_le_of_lt hw hδ_lt
  have hdg_diff : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) R⁻¹) := hg_diff.deriv isOpen_ball
  have hd2g_diff : DifferentiableOn ℂ (deriv (deriv g)) (ball (0 : ℂ) R⁻¹) :=
    hdg_diff.deriv isOpen_ball
  have hcomp : IsCompact (closedBall (0 : ℂ) δ) := isCompact_closedBall 0 δ
  have hne : (closedBall (0 : ℂ) δ).Nonempty := ⟨0, mem_closedBall_self (le_of_lt hδ_pos)⟩
  obtain ⟨w₁, _, hw₁⟩ := hcomp.exists_isMaxOn hne
    ((continuous_norm.comp_continuousOn (hdg_diff.continuousOn.mono hsub)))
  obtain ⟨w₂, _, hw₂⟩ := hcomp.exists_isMaxOn hne
    ((continuous_norm.comp_continuousOn (hd2g_diff.continuousOn.mono hsub)))
  set C₁ : ℝ := ‖deriv g w₁‖
  set C₂ : ℝ := ‖deriv (deriv g) w₂‖
  have hC₁_nn : 0 ≤ C₁ := norm_nonneg _
  have hC₂_nn : 0 ≤ C₂ := norm_nonneg _
  have hdg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv g w‖ ≤ C₁ := fun w hw => hw₁ hw
  have hd2g_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv (deriv g) w‖ ≤ C₂ := fun w hw => hw₂ hw
  have hg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w‖ ≤ C₁ * ‖w‖ := by
    intro w hw
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := g) (s := closedBall (0 : ℂ) δ) (C := C₁)
      (fun u hu => hg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hu)))
      hdg_le (convex_closedBall 0 δ) (mem_closedBall_self (le_of_lt hδ_pos)) hw
    simpa [hg0] using hmvt
  have hg_quad : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ ^ 2 := by
    intro w hw
    let φ : ℂ → ℂ := fun u => g u - deriv g 0 * u
    have hφ_diff : ∀ u ∈ closedBall (0 : ℂ) δ, DifferentiableAt ℂ φ u := by
      intro u hu
      exact (hg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hu))).sub
        (differentiableAt_id.const_mul (deriv g 0))
    have hφ_deriv : ∀ u ∈ closedBall (0 : ℂ) δ, deriv φ u = deriv g u - deriv g 0 := by
      intro u hu
      have h1 := (hg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hu))).hasDerivAt
      have h2 := (hasDerivAt_id u).const_mul (deriv g 0)
      have h3 : HasDerivAt φ (deriv g u - deriv g 0 * 1) u := h1.sub h2
      simpa using h3.deriv
    have hdg_sub : ∀ u ∈ closedBall (0 : ℂ) δ, ‖deriv g u - deriv g 0‖ ≤ C₂ * ‖u‖ := by
      intro u hu
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := deriv g) (s := closedBall (0 : ℂ) δ) (C := C₂)
        (fun v hv => hdg_diff.differentiableAt (isOpen_ball.mem_nhds (hsub hv)))
        hd2g_le (convex_closedBall 0 δ) (mem_closedBall_self (le_of_lt hδ_pos)) hu
      simpa using hmvt
    have hseg : ∀ u ∈ closedBall (0 : ℂ) ‖w‖, ‖deriv φ u‖ ≤ C₂ * ‖w‖ := by
      intro u hu
      have huδ : u ∈ closedBall (0 : ℂ) δ := by
        simp only [mem_closedBall_zero_iff] at hu hw ⊢
        exact le_trans hu hw
      rw [hφ_deriv u huδ]
      calc ‖deriv g u - deriv g 0‖ ≤ C₂ * ‖u‖ := hdg_sub u huδ
        _ ≤ C₂ * ‖w‖ := mul_le_mul_of_nonneg_left (by simpa [mem_closedBall_zero_iff] using hu) hC₂_nn
    have hmvt2 := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := φ) (s := closedBall (0 : ℂ) ‖w‖) (C := C₂ * ‖w‖) (x := (0 : ℂ)) (y := w)
      (fun u hu => hφ_diff u (by
        simp only [mem_closedBall_zero_iff] at hu hw ⊢
        exact le_trans hu hw))
      hseg (convex_closedBall 0 ‖w‖)
      (mem_closedBall_self (norm_nonneg w))
      (mem_closedBall_zero_iff.mpr le_rfl)
    have hφ0 : φ 0 = 0 := by simp [φ, hg0]
    rw [hφ0, sub_zero, sub_zero] at hmvt2
    calc ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ * ‖w‖ := hmvt2
      _ = C₂ * ‖w‖ ^ 2 := by ring
  exact ⟨δ, C₁, C₂, hδ_pos, hδ_lt, hC₁_nn, hC₂_nn, hdg_le, hg_le, hg_quad⟩

private lemma norm_sq_add_ge {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (_hc : 0 ≤ c)
    (htri : a - b ≤ c) : a ^ 2 - 2 * a * b ≤ c ^ 2 := by
  by_cases hsign : 0 ≤ a - b
  · have hsq := pow_le_pow_left₀ hsign htri 2
    nlinarith [sq_nonneg b]
  · nlinarith [sq_nonneg c]

private lemma le_of_sq_lt_sq_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) :
    a ≤ b := by
  nlinarith

private lemma exists_large_preimage {f g : ℂ → ℂ} {R δ C₁ C₂ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hδR : δ < R⁻¹) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹))
    (hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹)
    (hdg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖deriv g w‖ ≤ C₁)
    (hg_le : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w‖ ≤ C₁ * ‖w‖)
    (hg_quad : ∀ w ∈ closedBall (0 : ℂ) δ, ‖g w - deriv g 0 * w‖ ≤ C₂ * ‖w‖ ^ 2) :
    ∃ M₁ K_err : ℝ, 0 < M₁ ∧ 0 ≤ K_err ∧
      ∀ M ≥ M₁, ∀ w : ℂ,
        M ^ 2 + 2 * (deriv g 0 * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re + K_err / M < ‖w‖ ^ 2 →
        ∃ z : ℂ, M ≤ ‖z‖ ∧ f z = w := by
  set b₁ : ℂ := deriv g 0
  set C₃ : ℝ := 32 * ‖b₁‖ * C₁ + 16 * C₂
  set K_err : ℝ := 6 * C₃ + 1
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hK_pos : 0 < K_err := by linarith
  set M₁ : ℝ := max (max (4 * (R + 1)) (4 * δ⁻¹))
    (max (max (32 * C₁ + 4) (4 * ‖b₁‖ + 4)) (4 * K_err + 4))
  have hM₁_pos : 0 < M₁ := by
    have : (4 : ℝ) ≤ M₁ := le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  refine ⟨M₁, K_err, hM₁_pos, le_of_lt hK_pos, fun M hM w hw_gt => ?_⟩
  have hM4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ M₁ := le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hMR : 4 * (R + 1) ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hM
  have hMδ : 4 * δ⁻¹ ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hM
  have hMC₁ : 32 * C₁ + 4 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM
  have hMb₁ : 4 * ‖b₁‖ + 4 ≤ M :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hM
  have hMK : 4 * K_err + 4 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hM_pos : 0 < M := by linarith
  have hre_bound : |(b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re| ≤ ‖b₁‖ := by
    calc |(b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re|
        ≤ ‖b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)‖ := Complex.abs_re_le_norm _
      _ = ‖b₁‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hre_lo : -‖b₁‖ ≤ (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re :=
    (abs_le.mp hre_bound).1
  have hnorm_w_ge : M / 2 ≤ ‖w‖ := by
    have hsq_ge : (M / 2) ^ 2 < ‖w‖ ^ 2 := by
      have h1 : 2 * ‖b₁‖ ≤ M / 2 := by linarith
      have h2 : M / 2 ≤ M ^ 2 / 4 := by nlinarith
      have hK_nn : 0 ≤ K_err / M := by positivity
      nlinarith
    nlinarith [norm_nonneg w]
  let T : ℂ → ℂ := fun z => w - g z⁻¹
  let s : Set ℂ := closedBall w 1
  have hz_large : ∀ z ∈ s, M / 4 ≤ ‖z‖ ∧ R < ‖z‖ ∧ z⁻¹ ∈ closedBall (0 : ℂ) δ := by
    intro z hz
    have hzw : ‖z - w‖ ≤ 1 := by simpa [s, mem_closedBall, dist_eq_norm] using hz
    have hz_ge : M / 4 ≤ ‖z‖ := by
      have htri : ‖w‖ - ‖z - w‖ ≤ ‖z‖ := by
        have := norm_sub_norm_le w z
        rw [norm_sub_rev] at this
        linarith
      linarith
    have hzR : R < ‖z‖ := by linarith
    have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
    have hz_inv_δ : z⁻¹ ∈ closedBall (0 : ℂ) δ := by
      simp only [mem_closedBall_zero_iff, norm_inv]
      have h1 : δ⁻¹ ≤ ‖z‖ := by linarith
      rw [inv_le_comm₀ hz_pos hδ]
      exact h1
    exact ⟨hz_ge, hzR, hz_inv_δ⟩
  have hmaps : MapsTo T s s := by
    intro z hz
    obtain ⟨hz_ge, hzR, hz_inv_δ⟩ := hz_large z hz
    have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
    simp only [s, mem_closedBall, dist_eq_norm, T, sub_sub_cancel_left, norm_neg]
    calc ‖g z⁻¹‖ ≤ C₁ * ‖z⁻¹‖ := hg_le z⁻¹ hz_inv_δ
      _ = C₁ / ‖z‖ := by rw [norm_inv, div_eq_mul_inv]
      _ ≤ C₁ / (M / 4) := div_le_div_of_nonneg_left hC₁ (by linarith) hz_ge
      _ ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
  have hlip : LipschitzOnWith (1 / 2 : NNReal) T s := by
    refine Convex.lipschitzOnWith_of_nnnorm_deriv_le ?_ ?_ (convex_closedBall w 1)
    · intro z hz
      obtain ⟨_, hzR, hz_inv_δ⟩ := hz_large z hz
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hR hzR))
      have hwinv : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
        simp only [mem_closedBall_zero_iff] at hz_inv_δ
        simp only [mem_ball_zero_iff]
        exact lt_of_le_of_lt hz_inv_δ hδR
      exact (differentiableAt_const w).sub
        ((hg_diff.differentiableAt (isOpen_ball.mem_nhds hwinv)).comp z (differentiableAt_inv hz0))
    · intro z hz
      obtain ⟨hz_ge, hzR, hz_inv_δ⟩ := hz_large z hz
      have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
      have hwinv : z⁻¹ ∈ ball (0 : ℂ) R⁻¹ := by
        simp only [mem_closedBall_zero_iff] at hz_inv_δ
        simp only [mem_ball_zero_iff]
        exact lt_of_le_of_lt hz_inv_δ hδR
      have hdg : HasDerivAt g (deriv g z⁻¹) z⁻¹ :=
        (hg_diff.differentiableAt (isOpen_ball.mem_nhds hwinv)).hasDerivAt
      have hdT : HasDerivAt T (deriv g z⁻¹ * (z ^ 2)⁻¹) z := by
        have h1 : HasDerivAt T (0 - deriv g z⁻¹ * -(z ^ 2)⁻¹) z :=
          (hasDerivAt_const z w).sub (hdg.comp z (hasDerivAt_inv hz0))
        have hval : 0 - deriv g z⁻¹ * -(z ^ 2)⁻¹ = deriv g z⁻¹ * (z ^ 2)⁻¹ := by ring
        rwa [hval] at h1
      rw [← NNReal.coe_le_coe, coe_nnnorm, hdT.deriv]
      push_cast
      rw [norm_mul, norm_inv, norm_pow]
      calc ‖deriv g z⁻¹‖ * (‖z‖ ^ 2)⁻¹
          ≤ C₁ * (‖z‖ ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (hdg_le z⁻¹ hz_inv_δ) (by positivity)
        _ = C₁ / ‖z‖ ^ 2 := by rw [div_eq_mul_inv]
        _ ≤ C₁ / (M / 4) ^ 2 := div_le_div_of_nonneg_left hC₁ (by positivity)
            (pow_le_pow_left₀ (by linarith) hz_ge 2)
        _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T s s) :=
    ⟨by norm_num, fun x y => hlip x.2 y.2⟩
  obtain ⟨z, hz_mem, hz_fix, _, _⟩ := hcontr.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps (mem_closedBall_self zero_le_one) (edist_ne_top w (T w))
  obtain ⟨hz_ge, hzR, hz_inv_δ⟩ := hz_large z hz_mem
  have hfz : f z = w := by
    rw [hfg z hzR]
    have h1 : w - g z⁻¹ = z := hz_fix
    linear_combination -h1
  refine ⟨z, ?_, hfz⟩
  by_cases hw_huge : 2 * M < ‖w‖
  · have hzw : ‖z - w‖ ≤ 1 := by simpa [s, mem_closedBall, dist_eq_norm] using hz_mem
    have htri : ‖w‖ - ‖z - w‖ ≤ ‖z‖ := by
      have := norm_sub_norm_le w z
      rw [norm_sub_rev] at this
      linarith
    linarith
  · push Not at hw_huge
    have hz_pos : 0 < ‖z‖ := lt_trans hR hzR
    have hw_pos : 0 < ‖w‖ := by linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hz_pos)
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hw_pos)
    set e : ℂ := (b₁ * w⁻¹ - b₁ * z⁻¹) - (g z⁻¹ - b₁ * z⁻¹)
    have hz_decomp : z = (w - b₁ * w⁻¹) + e := by
      have h1 : w - g z⁻¹ = z := hz_fix
      linear_combination -h1
    have hgz_le : ‖g z⁻¹‖ ≤ C₁ / ‖z‖ := by
      calc ‖g z⁻¹‖ ≤ C₁ * ‖z⁻¹‖ := hg_le z⁻¹ hz_inv_δ
        _ = C₁ / ‖z‖ := by rw [norm_inv, div_eq_mul_inv]
    have hdiff_inv : ‖b₁ * w⁻¹ - b₁ * z⁻¹‖ ≤ 32 * ‖b₁‖ * C₁ / M ^ 2 := by
      have hzw_eq : z - w = -g z⁻¹ := by
        have h1 : w - g z⁻¹ = z := hz_fix
        linear_combination -h1
      have hid : b₁ * w⁻¹ - b₁ * z⁻¹ = b₁ * (z - w) * w⁻¹ * z⁻¹ := by
        field_simp [hw0, hz0]
      rw [hid, hzw_eq, norm_mul, norm_mul, norm_mul, norm_neg, norm_inv, norm_inv]
      have h1 : ‖b₁‖ * ‖g z⁻¹‖ * ‖w‖⁻¹ * ‖z‖⁻¹ ≤ ‖b₁‖ * (C₁ / ‖z‖) * ‖w‖⁻¹ * ‖z‖⁻¹ := by
        have hnn : 0 ≤ ‖b₁‖ := norm_nonneg _
        have hinv_nn : 0 ≤ ‖w‖⁻¹ * ‖z‖⁻¹ := by positivity
        have := mul_le_mul_of_nonneg_left hgz_le hnn
        have := mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (le_of_lt hw_pos))
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.mpr (le_of_lt hz_pos))
      have h2 : ‖b₁‖ * (C₁ / ‖z‖) * ‖w‖⁻¹ * ‖z‖⁻¹ = ‖b₁‖ * C₁ / (‖w‖ * ‖z‖ ^ 2) := by
        field_simp [ne_of_gt hw_pos, ne_of_gt hz_pos]
      have hden : (M / 2) * (M / 4) ^ 2 ≤ ‖w‖ * ‖z‖ ^ 2 :=
        mul_le_mul hnorm_w_ge (pow_le_pow_left₀ (by linarith) hz_ge 2) (by positivity) (by linarith)
      have h3 : ‖b₁‖ * C₁ / (‖w‖ * ‖z‖ ^ 2) ≤ ‖b₁‖ * C₁ / ((M / 2) * (M / 4) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden
      have h4 : ‖b₁‖ * C₁ / ((M / 2) * (M / 4) ^ 2) = 32 * ‖b₁‖ * C₁ / M ^ 3 := by
        field_simp [ne_of_gt hM_pos]
        ring
      have h5 : 32 * ‖b₁‖ * C₁ / M ^ 3 ≤ 32 * ‖b₁‖ * C₁ / M ^ 2 := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        nlinarith
      linarith
    have hquad_le : ‖g z⁻¹ - b₁ * z⁻¹‖ ≤ 16 * C₂ / M ^ 2 := by
      calc ‖g z⁻¹ - b₁ * z⁻¹‖ ≤ C₂ * ‖z⁻¹‖ ^ 2 := hg_quad z⁻¹ hz_inv_δ
        _ = C₂ / ‖z‖ ^ 2 := by rw [norm_inv, inv_pow, div_eq_mul_inv]
        _ ≤ C₂ / (M / 4) ^ 2 := div_le_div_of_nonneg_left hC₂ (by positivity)
            (pow_le_pow_left₀ (by linarith) hz_ge 2)
        _ = 16 * C₂ / M ^ 2 := by field_simp [ne_of_gt hM_pos]; ring
    have he_le : ‖e‖ ≤ C₃ / M ^ 2 := by
      calc ‖e‖ ≤ ‖b₁ * w⁻¹ - b₁ * z⁻¹‖ + ‖g z⁻¹ - b₁ * z⁻¹‖ := norm_sub_le _ _
        _ ≤ 32 * ‖b₁‖ * C₁ / M ^ 2 + 16 * C₂ / M ^ 2 := add_le_add hdiff_inv hquad_le
        _ = C₃ / M ^ 2 := by simp only [C₃]; ring
    have hu_norm : ‖w - b₁ * w⁻¹‖ ≤ 3 * M := by
      calc ‖w - b₁ * w⁻¹‖ ≤ ‖w‖ + ‖b₁ * w⁻¹‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖b₁‖ / ‖w‖ := by rw [norm_mul, norm_inv, div_eq_mul_inv]
        _ ≤ 2 * M + ‖b₁‖ / (M / 2) :=
            add_le_add hw_huge (div_le_div_of_nonneg_left (norm_nonneg _) (by linarith) hnorm_w_ge)
        _ ≤ 3 * M := by
          have : ‖b₁‖ / (M / 2) ≤ M := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          linarith
    have hcross : (starRingEnd ℂ w * (b₁ * w⁻¹)).re =
        (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re := by
      congr 1
      have hw_polar : w = (‖w‖ : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I w).symm
      have hconj : starRingEnd ℂ w = (‖w‖ : ℂ) * Complex.exp (-(w.arg : ℂ) * Complex.I) := by
        conv_lhs => rw [hw_polar]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        ring_nf
      have hwinv_polar : w⁻¹ = (‖w‖ : ℂ)⁻¹ * Complex.exp (-(w.arg : ℂ) * Complex.I) := by
        conv_lhs => rw [hw_polar]
        rw [mul_inv, ← Complex.exp_neg, neg_mul]
      rw [hconj, hwinv_polar]
      have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hw_pos)
      calc (‖w‖ : ℂ) * Complex.exp (-(w.arg : ℂ) * Complex.I) *
            (b₁ * ((‖w‖ : ℂ)⁻¹ * Complex.exp (-(w.arg : ℂ) * Complex.I)))
          = b₁ * ((‖w‖ : ℂ) * (‖w‖ : ℂ)⁻¹) *
            (Complex.exp (-(w.arg : ℂ) * Complex.I) * Complex.exp (-(w.arg : ℂ) * Complex.I)) := by
            ring
        _ = b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I) := by
            rw [mul_inv_cancel₀ hnorm_ne, mul_one, ← Complex.exp_add]
            congr 2
            push_cast
            ring
    have hu_sq : ‖w‖ ^ 2 - 2 * (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re ≤
        ‖w - b₁ * w⁻¹‖ ^ 2 := by
      have hexp : ‖w - b₁ * w⁻¹‖ ^ 2 =
          ‖w‖ ^ 2 - 2 * (starRingEnd ℂ w * (b₁ * w⁻¹)).re + ‖b₁ * w⁻¹‖ ^ 2 := by
        simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
          Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [hexp, hcross]
      linarith [sq_nonneg ‖b₁ * w⁻¹‖]
    have hz_sq : ‖w - b₁ * w⁻¹‖ ^ 2 - 2 * ‖w - b₁ * w⁻¹‖ * ‖e‖ ≤ ‖z‖ ^ 2 := by
      rw [hz_decomp]
      have htri : ‖w - b₁ * w⁻¹‖ - ‖e‖ ≤ ‖(w - b₁ * w⁻¹) + e‖ := by
        have := norm_sub_norm_le (w - b₁ * w⁻¹) (-e)
        simpa [sub_neg_eq_add] using this
      exact norm_sq_add_ge (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) htri
    have herr : 2 * ‖w - b₁ * w⁻¹‖ * ‖e‖ ≤ 6 * C₃ / M := by
      calc 2 * ‖w - b₁ * w⁻¹‖ * ‖e‖
          ≤ 2 * (3 * M) * (C₃ / M ^ 2) := by
            apply mul_le_mul (by linarith only [hu_norm]) he_le (norm_nonneg e) (by linarith only [hM_pos])
        _ = 6 * C₃ / M := by field_simp [ne_of_gt hM_pos]; ring
    have hz_sq_gt : M ^ 2 < ‖z‖ ^ 2 := by
      have hK_lt : 6 * C₃ < K_err := by
        dsimp only [K_err]
        linarith
      have h1 : 6 * C₃ / M < K_err / M := div_lt_div_of_pos_right hK_lt hM_pos
      linarith only [hw_gt, hu_sq, hz_sq, herr, h1]
    exact le_of_sq_lt_sq_nonneg (le_of_lt hM_pos) (norm_nonneg z) hz_sq_gt

private lemma volume_star_domain_eq (b₁ : ℂ) {M K_err : ℝ}
    (hpos : ∀ θ : ℝ, 0 < M ^ 2 + 2 * (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re + K_err / M) :
    volume {w : ℂ | ‖w‖ ^ 2 ≤
        M ^ 2 + 2 * (b₁ * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re + K_err / M} =
      ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) := by
  let q : ℝ → ℝ := fun θ =>
    M ^ 2 + 2 * (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re + K_err / M
  let Ω : Set ℂ := {w : ℂ | ‖w‖ ^ 2 ≤ q w.arg}
  have hq_cont : Continuous q := by
    dsimp only [q]
    fun_prop
  have hΩ_vol : volume Ω = ∫⁻ z : ℂ, Ω.indicator 1 z := by
    rw [lintegral_indicator_one]
    have hΩ_meas : MeasurableSet Ω :=
      measurableSet_le (continuous_norm.pow 2).measurable (hq_cont.measurable.comp Complex.measurable_arg)
    exact hΩ_meas
  rw [hΩ_vol, lintegral_complex_polar]
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ^ 2 ≤ q p.2}
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_fst.pow 2) (hq_cont.comp continuous_snd)).measurableSet
  have hcongr :
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * Ω.indicator 1 ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) =
      ∫⁻ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * S.indicator 1 p := by
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p hp => ?_)
    have hiff : (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) ∈ Ω ↔ p ∈ S := by
      simp only [Ω, S, mem_ofPred_eq, norm_ofReal_mul_exp_I hp.1 p.2, arg_ofReal_mul_exp_I hp.1 hp.2]
    by_cases h : p ∈ S
    · simp only [indicator_of_mem (hiff.mpr h), indicator_of_mem h, Pi.one_apply]
    · simp only [indicator_of_notMem (mt hiff.mp h), indicator_of_notMem h]
  rw [hcongr]
  have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * S.indicator 1 p) :=
    (ENNReal.continuous_ofReal.comp continuous_fst).measurable.mul (measurable_const.indicator hS_meas)
  rw [Measure.volume_eq_prod, MeasureTheory.setLIntegral_prod_symm _ hmeas.aemeasurable]
  have hinner : ∀ θ : ℝ,
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * S.indicator 1 (ρ, θ) =
        ENNReal.ofReal (q θ / 2) := by
    intro θ
    have hqθ : 0 < q θ := hpos θ
    have hsq_pos : 0 < Real.sqrt (q θ) := Real.sqrt_pos.mpr hqθ
    have hcut :
        ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * S.indicator 1 (ρ, θ) =
        ∫⁻ ρ in Ioc (0 : ℝ) (Real.sqrt (q θ)), ENNReal.ofReal ρ := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      refine lintegral_congr fun ρ => ?_
      by_cases hρ : ρ ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hρ]
        have hρ0 : 0 < ρ := hρ
        have hle_iff : ρ ^ 2 ≤ q θ ↔ ρ ≤ Real.sqrt (q θ) := by
          constructor
          · intro h
            rw [← Real.sqrt_sq (le_of_lt hρ0)]
            exact Real.sqrt_le_sqrt h
          · intro h
            calc ρ ^ 2 ≤ Real.sqrt (q θ) ^ 2 := pow_le_pow_left₀ (le_of_lt hρ0) h 2
              _ = q θ := Real.sq_sqrt (le_of_lt hqθ)
        by_cases h2 : ρ ≤ Real.sqrt (q θ)
        · have hSmem : (ρ, θ) ∈ S := hle_iff.mpr h2
          have hIoc : ρ ∈ Ioc (0 : ℝ) (Real.sqrt (q θ)) := ⟨hρ0, h2⟩
          simp only [indicator_of_mem hSmem, indicator_of_mem hIoc, Pi.one_apply, mul_one]
        · have hSnot : (ρ, θ) ∉ S := fun hm => h2 (hle_iff.mp hm)
          have hnot : ρ ∉ Ioc 0 (Real.sqrt (q θ)) := fun hm => h2 hm.2
          simp only [indicator_of_notMem hSnot, mul_zero, indicator_of_notMem hnot]
      · have hnot : ρ ∉ Ioc 0 (Real.sqrt (q θ)) := fun hm => hρ hm.1
        rw [indicator_of_notMem hρ, indicator_of_notMem hnot]
    rw [hcut]
    have hint_r : IntegrableOn (fun ρ : ℝ => ρ) (Ioc 0 (Real.sqrt (q θ))) :=
      (continuous_id.continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_r
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ; exact le_of_lt hρ.1)]
    congr 1
    rw [← intervalIntegral.integral_of_le (le_of_lt hsq_pos)]
    have hd : ∀ ρ ∈ uIcc (0 : ℝ) (Real.sqrt (q θ)), HasDerivAt (fun t : ℝ => t ^ 2 / 2) ρ ρ := by
      intro ρ _
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (((2 : ℕ) : ℝ) * ρ ^ (2 - 1) / 2) ρ :=
        (hasDerivAt_pow 2 ρ).div_const 2
      have hval : ((2 : ℕ) : ℝ) * ρ ^ (2 - 1) / 2 = ρ := by norm_num
      rwa [hval] at h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (continuous_id.intervalIntegrable _ _)]
    rw [Real.sq_sqrt (le_of_lt hqθ)]
    ring
  have houter :
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * S.indicator 1 (ρ, θ) =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (q θ / 2) :=
    setLIntegral_congr_fun measurableSet_Ioo (fun θ _ => hinner θ)
  rw [houter]
  have hint_q : IntegrableOn (fun θ => q θ / 2) (Ioo (-Real.pi) Real.pi) :=
    ((hq_cont.div_const 2).continuousOn.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_q
    (Filter.Eventually.of_forall fun θ => show (0 : ℝ) ≤ q θ / 2 by linarith [hpos θ])]
  congr 1
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have htrig : ∫ θ in (-Real.pi)..Real.pi,
      (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re = 0 := by
    have hre : ∀ θ : ℝ, (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re =
        b₁.re * Real.cos (2 * θ) + b₁.im * Real.sin (2 * θ) := by
      intro θ
      rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        neg_mul, Real.cos_neg, Real.sin_neg]
      ring
    simp_rw [hre]
    let F : ℝ → ℝ := fun θ => b₁.re / 2 * Real.sin (2 * θ) - b₁.im / 2 * Real.cos (2 * θ)
    have hdF : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt F (b₁.re * Real.cos (2 * θ) + b₁.im * Real.sin (2 * θ)) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => b₁.re / 2 * Real.sin (2 * t))
          (b₁.re / 2 * (Real.cos (2 * θ) * (2 * 1))) θ :=
        ((Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul (b₁.re / 2)
      have h2 : HasDerivAt (fun t : ℝ => b₁.im / 2 * Real.cos (2 * t))
          (b₁.im / 2 * (-Real.sin (2 * θ) * (2 * 1))) θ :=
        ((Real.hasDerivAt_cos (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)).const_mul (b₁.im / 2)
      have h3 : HasDerivAt F
          (b₁.re / 2 * (Real.cos (2 * θ) * (2 * 1)) - b₁.im / 2 * (-Real.sin (2 * θ) * (2 * 1))) θ :=
        h1.sub h2
      have hval : b₁.re / 2 * (Real.cos (2 * θ) * (2 * 1)) -
          b₁.im / 2 * (-Real.sin (2 * θ) * (2 * 1)) =
          b₁.re * Real.cos (2 * θ) + b₁.im * Real.sin (2 * θ) := by ring
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF
      ((show Continuous (fun x : ℝ => b₁.re * Real.cos (2 * x) + b₁.im * Real.sin (2 * x)) by
        fun_prop).intervalIntegrable _ _)]
    simp [F, mul_neg, Real.sin_neg, Real.cos_neg, Real.sin_two_pi, Real.cos_two_pi]
  have hsplit : (fun θ : ℝ => q θ / 2) =
      fun θ => (M ^ 2 + K_err / M) / 2 + (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re := by
    funext θ
    dsimp only [q]
    ring
  rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const
    (by
      have hcont_t : Continuous (fun θ : ℝ => (b₁ * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re) := by
        fun_prop
      exact hcont_t.intervalIntegrable _ _),
    htrig, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

theorem gronwall_area : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H2 := by
  intro f R hR hf_diff hf_inj hf_asymp
  let g : ℂ → ℂ := fun w => if w = 0 then 0 else f w⁻¹ - w⁻¹
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) R⁻¹) :=
    g_differentiableOn hR hf_diff hf_asymp
  have hg0 : g 0 = 0 := if_pos rfl
  have hfg : ∀ z : ℂ, R < ‖z‖ → f z = z + g z⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (lt_trans hR hz))
    have hinv0 : z⁻¹ ≠ 0 := inv_ne_zero hz0
    simp only [g, if_neg hinv0, inv_inv]
    ring
  obtain ⟨δ, C₁, C₂, hδ, hδR, hC₁, hC₂, hdg_le, hg_le, hg_quad⟩ :=
    g_local_bounds hR hg_diff hg0
  obtain ⟨M₁, K_err, hM₁_pos, hK_nn, hpre⟩ :=
    exists_large_preimage hR hδ hδR hC₁ hC₂ hg_diff hfg hdg_le hg_le hg_quad
  set K : Set ℂ := (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ
  have hbound_r : ∀ r : ℝ, R < r → volume K ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
    intro r hRr
    set M₂ : ℝ := max M₁ (max (r + 1) (2 * ‖deriv g 0‖ + 2))
    have hbound_M : ∀ M : ℝ, M₂ ≤ M →
        volume K ≤ ENNReal.ofReal (Real.pi * r ^ 2 + Real.pi * K_err / M) := by
      intro M hM
      have hMM₁ : M₁ ≤ M := le_trans (le_max_left _ _) hM
      have hrM : r < M := lt_of_lt_of_le (by linarith) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hM))
      have hMb : 2 * ‖deriv g 0‖ + 2 ≤ M :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hM)
      have hM_pos : 0 < M := lt_of_lt_of_le hM₁_pos hMM₁
      let A : Set ℂ := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < M}
      let U : Set ℂ := (f '' {z : ℂ | M ≤ ‖z‖})ᶜ
      let Ω : Set ℂ := {w : ℂ | ‖w‖ ^ 2 ≤
          M ^ 2 + 2 * (deriv g 0 * Complex.exp ((-2 * w.arg : ℝ) * Complex.I)).re + K_err / M}
      have hA_sub : A ⊆ (closedBall (0 : ℂ) R)ᶜ := fun z hz => by
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        linarith [hz.1]
      have hM_sub : {z : ℂ | M ≤ ‖z‖} ⊆ (closedBall (0 : ℂ) R)ᶜ := fun z hz => by
        have hz' : M ≤ ‖z‖ := hz
        simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        linarith
      have hK_sub_U : K ⊆ U := by
        intro w hw hmem
        exact hw (image_mono hM_sub hmem)
      have hfA_sub_U : f '' A ⊆ U := by
        rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hfeq⟩
        have hzeq : z₁ = z₂ := hf_inj (hA_sub hz₁) (hM_sub hz₂) hfeq.symm
        subst hzeq
        have h1 : ‖z₁‖ < M := hz₁.2
        have h2 : M ≤ ‖z₁‖ := hz₂
        linarith
      have hdisj : Disjoint K (f '' A) := by
        rw [Set.disjoint_left]
        intro w hwK hwA
        exact hwK (image_mono hA_sub hwA)
      have hU_sub_Ω : U ⊆ Ω := by
        intro w hwU
        by_contra hnot
        simp only [Ω, mem_ofPred_eq, not_le] at hnot
        obtain ⟨z, hzM, hfz⟩ := hpre M hMM₁ w hnot
        exact hwU ⟨z, hzM, hfz⟩
      have hq_pos : ∀ θ : ℝ,
          0 < M ^ 2 + 2 * (deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re + K_err / M := by
        intro θ
        have hre_b : |(deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re| ≤ ‖deriv g 0‖ := by
          calc |(deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)).re|
              ≤ ‖deriv g 0 * Complex.exp ((-2 * θ : ℝ) * Complex.I)‖ := Complex.abs_re_le_norm _
            _ = ‖deriv g 0‖ := by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hre_lo := (abs_le.mp hre_b).1
        have hK_div : 0 ≤ K_err / M := div_nonneg hK_nn (le_of_lt hM_pos)
        nlinarith
      have h1 : volume K + ENNReal.ofReal (Real.pi * (M ^ 2 - r ^ 2)) ≤ volume (K ∪ f '' A) := by
        rw [measure_union hdisj (annulus_measurable_image hRr hf_diff)]
        exact add_le_add le_rfl (volume_image_annulus_ge hR hRr hrM hf_diff hf_inj hg_diff hfg)
      have h2 : volume (K ∪ f '' A) ≤ ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) := by
        calc volume (K ∪ f '' A) ≤ volume U := measure_mono (union_subset hK_sub_U hfA_sub_U)
          _ ≤ volume Ω := measure_mono hU_sub_Ω
          _ = ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) :=
              volume_star_domain_eq (deriv g 0) hq_pos
      have h3 : ENNReal.ofReal (Real.pi * M ^ 2 + Real.pi * K_err / M) =
          ENNReal.ofReal (Real.pi * r ^ 2 + Real.pi * K_err / M) +
            ENNReal.ofReal (Real.pi * (M ^ 2 - r ^ 2)) := by
        have hdiff_nn : 0 ≤ Real.pi * (M ^ 2 - r ^ 2) :=
          mul_nonneg (le_of_lt Real.pi_pos) (by nlinarith [lt_trans hR hRr, hrM])
        rw [← ENNReal.ofReal_add (by positivity) hdiff_nn]
        congr 1; ring
      have htot := le_trans h1 h2
      rw [h3] at htot
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htot
    have htend : Tendsto (fun M : ℝ => ENNReal.ofReal (Real.pi * r ^ 2 + Real.pi * K_err / M))
        atTop (𝓝 (ENNReal.ofReal (Real.pi * r ^ 2))) := by
      have hdiv : Tendsto (fun M : ℝ => Real.pi * K_err / M) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hadd : Tendsto (fun M : ℝ => Real.pi * r ^ 2 + Real.pi * K_err / M) atTop
          (𝓝 (Real.pi * r ^ 2 + 0)) := tendsto_const_nhds.add hdiv
      rw [add_zero] at hadd
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hadd
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨M₂, hbound_M⟩)
  have htend_r : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.pi * (R + 1 / ((n : ℝ) + 1)) ^ 2))
      atTop (𝓝 (ENNReal.ofReal (Real.pi * R ^ 2))) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ => Real.pi * (R + 1 / ((n : ℝ) + 1)) ^ 2) atTop
        (𝓝 (Real.pi * (R + 0) ^ 2)) :=
      ((tendsto_const_nhds.add h1).pow 2).const_mul Real.pi
    rw [add_zero] at h2
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
  refine ge_of_tendsto htend_r (Filter.Eventually.of_forall fun n => ?_)
  exact hbound_r (R + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

end Proof_H2

end OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H2 :=
  OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.Proof_H2.gronwall_area
