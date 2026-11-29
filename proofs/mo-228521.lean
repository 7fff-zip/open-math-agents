import OMAStatements.S_mo_228521
import Mathlib

namespace OMA.P_mo_228521

open MeasureTheory Filter Topology Set

/-- One half on `(0,1]`. -/
noncomputable def i1 : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun _ => (1 / 2 : ℝ))

/-- One half on `(-1,0]`. -/
noncomputable def i2 : ℝ → ℝ := (Ioc (-1 : ℝ) 0).indicator (fun _ => (1 / 2 : ℝ))

/-- The profile: mean zero, `L¹` norm one. -/
noncomputable def φ (x : ℝ) : ℝ := i1 x - i2 x

/-- The family `p ε x = φ (x / ε) / ε`. -/
noncomputable def pp (ε x : ℝ) : ℝ := φ (x / ε) / ε

lemma i1_int : Integrable i1 := by
  unfold i1
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

lemma i2_int : Integrable i2 := by
  unfold i2
  exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc

lemma φ_int : Integrable φ := i1_int.sub i2_int

lemma i1_integral : ∫ x, i1 x = 1 / 2 := by
  unfold i1
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by norm_num)]
  norm_num

lemma i2_integral : ∫ x, i2 x = 1 / 2 := by
  unfold i2
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by norm_num)]
  norm_num

lemma φ_integral : ∫ x, φ x = 0 := by
  unfold φ
  rw [integral_sub i1_int i2_int, i1_integral, i2_integral]
  norm_num

lemma abs_φ_le (x : ℝ) : |φ x| ≤ i1 x + i2 x := by
  unfold φ
  have h1 : 0 ≤ i1 x := by unfold i1; apply indicator_nonneg; intros; norm_num
  have h2 : 0 ≤ i2 x := by unfold i2; apply indicator_nonneg; intros; norm_num
  rw [abs_le]
  constructor <;> linarith

lemma abs_φ_integral : ∫ x, |φ x| ≤ 1 := by
  have h := integral_mono φ_int.abs (i1_int.add i2_int) abs_φ_le
  simp only [Pi.add_apply] at h
  rw [integral_add i1_int i2_int, i1_integral, i2_integral] at h
  linarith

lemma pp_int (ε : ℝ) (hε : 0 < ε) : Integrable (pp ε) := by
  unfold pp
  exact (φ_int.comp_div hε.ne').div_const ε

lemma pp_abs (ε : ℝ) (hε : 0 < ε) : ∫ x, |pp ε x| ≤ 1 := by
  unfold pp
  have : (fun x => |φ (x / ε) / ε|) = fun x => (fun y => |φ y|) (x / ε) / ε := by
    funext x
    rw [abs_div, abs_of_pos hε]
  rw [this, integral_div, Measure.integral_comp_div (fun y => |φ y|) ε, abs_of_pos hε,
    smul_eq_mul, mul_div_cancel_left₀ _ hε.ne']
  exact abs_φ_integral

lemma pp_pair (ε : ℝ) (hε : 0 < ε) (ψ : ℝ → ℝ) :
    ∫ x, pp ε x * ψ x = ∫ y, φ y * ψ (ε * y) := by
  unfold pp
  have : (fun x => φ (x / ε) / ε * ψ x) = fun x => (fun y => φ y * ψ (ε * y)) (x / ε) / ε := by
    funext x
    have hx : ε * (x / ε) = x := by field_simp
    simp only []
    rw [hx]
    ring
  rw [this, integral_div, Measure.integral_comp_div (fun y => φ y * ψ (ε * y)) ε, abs_of_pos hε,
    smul_eq_mul, mul_div_cancel_left₀ _ hε.ne']

lemma pp_tends : OMA.S_mo_228521.TendsToZeroInDistributions pp := by
  intro ψ hψ hsupp
  have hc : Continuous ψ := hψ.continuous
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hsupp
  have h1 : Tendsto (fun ε => ∫ y, φ y * ψ (ε * y)) (𝓝[>] 0) (𝓝 (∫ y, φ y * ψ 0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun y => |φ y| * C)
    · apply Eventually.of_forall
      intro ε
      exact φ_int.aestronglyMeasurable.mul
        ((hc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro ε
      apply Eventually.of_forall
      intro y
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    · exact φ_int.abs.mul_const C
    · apply Eventually.of_forall
      intro y
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      have : Continuous (fun ε : ℝ => φ y * ψ (ε * y)) :=
        continuous_const.mul (hc.comp (continuous_id.mul continuous_const))
      have h0 := this.tendsto 0
      simpa using h0
  have h2 : ∫ y, φ y * ψ 0 = 0 := by
    rw [integral_mul_const, φ_integral, zero_mul]
  rw [h2] at h1
  apply h1.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (pp_pair ε hε ψ).symm

/-- The bump used as test function. -/
noncomputable def bump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

noncomputable def ψ0 : ℝ → ℝ := bump.normed volume

lemma φψ (x : ℝ) : φ x * ψ0 x = ψ0 x / 2 := by
  by_cases hx : x ∈ Metric.ball (1 / 2 : ℝ) (1 / 2)
  · rw [Real.ball_eq_Ioo] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have e1 : i1 x = 1 / 2 := by
      unfold i1
      rw [indicator_of_mem]
      constructor <;> linarith
    have e2 : i2 x = 0 := by
      unfold i2
      rw [indicator_of_notMem]
      intro h
      obtain ⟨_, h2⟩ := h
      linarith
    unfold φ
    rw [e1, e2]
    ring
  · have : ψ0 x = 0 := by
      unfold ψ0
      have hs := bump.support_normed_eq (μ := volume)
      have : x ∉ Function.support (bump.normed volume) := by
        rw [hs]
        exact hx
      simpa using this
    rw [this]
    ring

end OMA.P_mo_228521

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_228521.main) := by
  intro h
  have H := h OMA.P_mo_228521.pp OMA.P_mo_228521.pp_int OMA.P_mo_228521.pp_abs
    OMA.P_mo_228521.pp_tends OMA.P_mo_228521.ψ0 OMA.P_mo_228521.bump.contDiff_normed
    OMA.P_mo_228521.bump.hasCompactSupport_normed
  have hK : Tendsto (fun ε : ℝ => ∫ x, ε * OMA.P_mo_228521.pp ε (ε * x) * OMA.P_mo_228521.ψ0 x)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hval : ∫ x, OMA.P_mo_228521.φ x * OMA.P_mo_228521.ψ0 x = 1 / 2 := by
      simp_rw [OMA.P_mo_228521.φψ]
      rw [integral_div]
      unfold OMA.P_mo_228521.ψ0
      rw [OMA.P_mo_228521.bump.integral_normed]
    rw [← hval]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : (0 : ℝ) < ε := hε
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp only [OMA.P_mo_228521.pp]
    rw [mul_div_cancel_left₀ _ hε'.ne', mul_div_cancel₀ _ hε'.ne']
  have := tendsto_nhds_unique H hK
  norm_num at this
