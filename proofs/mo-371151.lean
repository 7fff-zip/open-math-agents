import OMAStatements.S_mo_371151
import Mathlib

namespace OMA.P371151
open MeasureTheory ENNReal Set

/-- Majorant of the kernel as a function of `s = |x - y|`. -/
noncomputable def κ (L M : ℝ) (s : ℝ) : ℝ :=
  if s ≤ 1 then L * s ^ (-(1/2 : ℝ)) else 2 * M * s ^ (-(3/2 : ℝ))

lemma κ_meas (L M : ℝ) : Measurable (κ L M) := by
  unfold κ
  exact Measurable.ite measurableSet_Iic (measurable_const.mul (measurable_id.pow_const _))
    (measurable_const.mul (measurable_id.pow_const _))

lemma kernel_bound (φ : ℝ → ℂ) (L : NNReal) (hφ : LipschitzWith L φ) (M : ℝ)
    (hM : ∀ x, ‖φ x‖ ≤ M) (x y : ℝ) :
    ‖(φ x - φ y) / ((|x - y| ^ (3 / 2 : ℝ) : ℝ) : ℂ)‖ ≤ κ L M |x - y| := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set t := |x - y| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have hlip : ‖φ x - φ y‖ ≤ L * t := by
    have := hφ.dist_le_mul x y
    rwa [dist_eq_norm, Real.dist_eq] at this
  have hbd : ‖φ x - φ y‖ ≤ 2 * M := by
    calc ‖φ x - φ y‖ ≤ ‖φ x‖ + ‖φ y‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM x, hM y]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht0 _)]
  rcases ht0.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num)]
    unfold κ
    rw [if_pos (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
    simp
  have h32 : t ^ (3/2 : ℝ) = t * t ^ (1/2 : ℝ) := by
    rw [← Real.rpow_one_add' ht0 (by norm_num)]; norm_num
  have hp : 0 < t ^ (3/2 : ℝ) := Real.rpow_pos_of_pos hpos _
  unfold κ
  split_ifs with h1
  · rw [Real.rpow_neg ht0, div_le_iff₀ hp, h32]
    have : 0 < t ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hpos _
    calc ‖φ x - φ y‖ ≤ L * t := hlip
      _ = L * (t ^ (1/2 : ℝ))⁻¹ * (t * t ^ (1/2 : ℝ)) := by field_simp
  · rw [Real.rpow_neg ht0, div_le_iff₀ hp]
    calc ‖φ x - φ y‖ ≤ 2 * M := hbd
      _ = 2 * M * (t ^ (3/2 : ℝ))⁻¹ * t ^ (3/2 : ℝ) := by field_simp

lemma κ_integrableOn (L M : ℝ) : IntegrableOn (κ L M) (Ioi 0) := by
  have h1 : IntegrableOn (κ L M) (Ioc 0 1) := by
    have : IntegrableOn (fun s : ℝ => L * s ^ (-(1/2 : ℝ))) (Ioc 0 1) := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (r := -(1/2 : ℝ)) (by norm_num)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi
      exact hi.const_mul L
    refine this.congr_fun (fun s hs => ?_) measurableSet_Ioc
    unfold κ; rw [if_pos hs.2]
  have h2 : IntegrableOn (κ L M) (Ioi 1) := by
    have : IntegrableOn (fun s : ℝ => 2 * M * s ^ (-(3/2 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    refine this.congr_fun (fun s hs => ?_) measurableSet_Ioi
    unfold κ; rw [if_neg (not_le.mpr hs)]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h1.union h2

lemma κabs_integrable (L M : ℝ) : Integrable (fun t => κ L M |t|) := by
  have hf : IntegrableOn (fun t => κ L M |t|) (Ioi 0) := by
    refine (κ_integrableOn L M).congr_fun (fun s hs => ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hs)]
  have int_Iic : IntegrableOn (fun x ↦ κ L M |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  have := int_Iic.union hf
  rwa [Iic_union_Ioi, integrableOn_univ] at this

end OMA.P371151

namespace OMA.P371151
open MeasureTheory ENNReal

lemma pointwise (k f : ℝ → ℝ≥0∞) (hk : Measurable k) (hf : Measurable f) (x : ℝ) :
    (∫⁻ y, k (x - y) * f y) ^ (2:ℝ) ≤ (∫⁻ t, k t) * ∫⁻ y, k (x - y) * f y ^ (2:ℝ) := by
  have hkx : Measurable fun y => k (x - y) := hk.comp (measurable_const.sub measurable_id)
  have e1 : ∀ y, k (x - y) * f y = (k (x - y) ^ (1/2:ℝ)) * (k (x - y) ^ (1/2:ℝ) * f y) := by
    intro y
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (x := k (x - y)) (1/2) (1/2) (by norm_num)
      (by norm_num)]
    norm_num
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (f := fun y => k (x - y) ^ (1/2:ℝ)) (g := fun y => k (x - y) ^ (1/2:ℝ) * f y)
    (hkx.pow_const _).aemeasurable ((hkx.pow_const _).mul hf).aemeasurable
  simp only [Pi.mul_apply] at hH
  simp_rw [← e1] at hH
  have e2 : ∀ y, (k (x - y) ^ (1/2:ℝ)) ^ (2:ℝ) = k (x - y) := by
    intro y; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ y, (k (x - y) ^ (1/2:ℝ) * f y) ^ (2:ℝ) = k (x - y) * f y ^ (2:ℝ) := by
    intro y; rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2]
  simp_rw [e2, e3] at hH
  rw [lintegral_sub_left_eq_self (fun t => k t) x] at hH
  calc (∫⁻ y, k (x - y) * f y) ^ (2:ℝ)
      ≤ ((∫⁻ t, k t) ^ (1/2:ℝ) * (∫⁻ y, k (x - y) * f y ^ (2:ℝ)) ^ (1/2:ℝ)) ^ (2:ℝ) :=
        ENNReal.rpow_le_rpow hH (by norm_num)
    _ = (∫⁻ t, k t) * ∫⁻ y, k (x - y) * f y ^ (2:ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        norm_num

lemma schur (k f : ℝ → ℝ≥0∞) (hk : Measurable k) (hf : Measurable f) :
    ∫⁻ x, (∫⁻ y, k (x - y) * f y) ^ (2:ℝ) ≤ (∫⁻ t, k t) ^ 2 * ∫⁻ y, f y ^ (2:ℝ) := by
  calc ∫⁻ x, (∫⁻ y, k (x - y) * f y) ^ (2:ℝ)
      ≤ ∫⁻ x, (∫⁻ t, k t) * ∫⁻ y, k (x - y) * f y ^ (2:ℝ) :=
        lintegral_mono fun x => pointwise k f hk hf x
    _ = (∫⁻ t, k t) * ∫⁻ x, ∫⁻ y, k (x - y) * f y ^ (2:ℝ) := by
        rw [lintegral_const_mul _ (Measurable.lintegral_prod_right
          ((hk.comp measurable_sub).mul ((hf.pow_const _).comp measurable_snd)))]
    _ = (∫⁻ t, k t) * ∫⁻ y, ∫⁻ x, k (x - y) * f y ^ (2:ℝ) := by
        rw [lintegral_lintegral_swap]
        exact ((hk.comp measurable_sub).mul ((hf.pow_const _).comp measurable_snd)).aemeasurable
    _ = (∫⁻ t, k t) ^ 2 * ∫⁻ y, f y ^ (2:ℝ) := by
        have : ∀ y, ∫⁻ x, k (x - y) * f y ^ (2:ℝ) = (∫⁻ t, k t) * f y ^ (2:ℝ) := by
          intro y
          rw [lintegral_mul_const (f := fun x => k (x - y)) _
            (hk.comp (measurable_id.sub measurable_const)),
            lintegral_sub_right_eq_self (fun t => k t) y]
        simp_rw [this]
        rw [lintegral_const_mul _ (hf.pow_const _), pow_two, mul_assoc]

end OMA.P371151

open MeasureTheory ENNReal OMA.P371151 in
theorem OMA.solution : type_of% @OMA.S_mo_371151.main := by
  intro φ hφ hsupp
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hsupp hφ (by simp)
  obtain ⟨M, hM⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  set k : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (κ L M |t|) with hk_def
  have hk : Measurable k := ENNReal.measurable_ofReal.comp ((κ_meas L M).comp measurable_abs)
  have hA : (∫⁻ t, k t) ≠ ⊤ := ((κabs_integrable L M).lintegral_lt_top).ne
  refine ⟨(∫⁻ t, k t).toNNReal, fun u hu => ?_⟩
  rw [ENNReal.coe_toNNReal hA]
  set u' := hu.1.mk u with hu'_def
  have hu'm : Measurable u' := hu.1.stronglyMeasurable_mk.measurable
  have hae : u =ᵐ[volume] u' := hu.1.ae_eq_mk
  have hTu : OMA.S_mo_371151.T φ u = OMA.S_mo_371151.T φ u' := by
    funext x
    unfold OMA.S_mo_371151.T
    refine integral_congr_ae (hae.mono fun y hy => ?_)
    simp only [hy]
  rw [hTu, eLpNorm_congr_ae hae]
  set f : ℝ → ℝ≥0∞ := fun y => ‖u' y‖ₑ with hf_def
  have hf : Measurable f := hu'm.enorm
  have hpt : ∀ x, ‖OMA.S_mo_371151.T φ u' x‖ₑ ≤ ∫⁻ y, k (x - y) * f y := by
    intro x
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun y => ?_)
    rw [enorm_mul]
    gcongr
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (kernel_bound φ L hL M hM x y)
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 h2', eLpNorm_eq_lintegral_rpow_enorm_toReal h2 h2']
  simp only [ENNReal.toReal_ofNat]
  calc (∫⁻ x, ‖OMA.S_mo_371151.T φ u' x‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ))
      ≤ (∫⁻ x, (∫⁻ y, k (x - y) * f y) ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
        gcongr with x
        exact hpt x
    _ ≤ ((∫⁻ t, k t) ^ 2 * ∫⁻ y, f y ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
        gcongr
        exact schur k f hk hf
    _ = (∫⁻ t, k t) * (∫⁻ y, ‖u' y‖ₑ ^ (2:ℝ)) ^ (1 / (2:ℝ)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul]
        norm_num
        rfl
