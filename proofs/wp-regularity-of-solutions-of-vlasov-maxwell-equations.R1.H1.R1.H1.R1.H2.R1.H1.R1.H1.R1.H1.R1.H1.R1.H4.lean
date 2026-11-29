import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Ramp test functions recover increments of `V` from the weak bound on `∫ ψ • F`. -/

namespace OMA.VMRamp

open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter

/-- The trapezoidal ramp on `[a, b]` with slopes `1 / δ`. -/
noncomputable def ramp (a b δ : ℝ) (t : ℝ) : ℝ :=
  min 1 (max 0 (min ((t - a) / δ) ((b - t) / δ)))

lemma ramp_lip (a b δ : ℝ) (hδ : 0 < δ) :
    LipschitzWith (Real.toNNReal (1 / δ)) (ramp a b δ) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h1 : |(s - a) / δ - (t - a) / δ| = (1 / δ) * |s - t| := by
    rw [← sub_div, show s - a - (t - a) = s - t by ring, abs_div, abs_of_pos hδ]; ring
  have h2 : |(b - s) / δ - (b - t) / δ| = (1 / δ) * |s - t| := by
    rw [← sub_div, show b - s - (b - t) = -(s - t) by ring, abs_div, abs_neg, abs_of_pos hδ]; ring
  have hmin := abs_min_sub_min_le_max ((s - a) / δ) ((b - s) / δ) ((t - a) / δ) ((b - t) / δ)
  have hmax := abs_max_sub_max_le_abs (min ((s - a) / δ) ((b - s) / δ))
    (min ((t - a) / δ) ((b - t) / δ)) 0
  have hm1 := abs_min_sub_min_le_max (1 : ℝ) (max (min ((s - a) / δ) ((b - s) / δ)) 0)
    1 (max (min ((t - a) / δ) ((b - t) / δ)) 0)
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  simp only [ramp]
  rw [max_comm 0 (min ((s - a) / δ) ((b - s) / δ)), max_comm 0 (min ((t - a) / δ) ((b - t) / δ))]
  rw [h1, h2, max_self] at hmin
  simp only [sub_self, abs_zero] at hm1
  calc _ ≤ max 0 |max (min ((s - a) / δ) ((b - s) / δ)) 0 - max (min ((t - a) / δ) ((b - t) / δ)) 0| := hm1
    _ ≤ (1 / δ) * |s - t| := max_le (by positivity) (hmax.trans hmin)

lemma ramp_eq_zero_left {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) : ramp a b δ t = 0 := by
  have : (t - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp only [ramp]
  rw [max_eq_left ((min_le_left _ _).trans this), min_eq_right (by norm_num)]

lemma ramp_eq_zero_right {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) : ramp a b δ t = 0 := by
  have : (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp only [ramp]
  rw [max_eq_left ((min_le_right _ _).trans this), min_eq_right (by norm_num)]

lemma ramp_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (h1 : a + δ ≤ t) (h2 : t ≤ b - δ) :
    ramp a b δ t = 1 := by
  have e1 : 1 ≤ (t - a) / δ := by rw [le_div_iff₀ hδ]; linarith
  have e2 : 1 ≤ (b - t) / δ := by rw [le_div_iff₀ hδ]; linarith
  simp only [ramp]
  exact min_eq_left ((le_min e1 e2).trans (le_max_right _ _))

lemma ramp_eq_up {a b δ t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a) (h0 : a ≤ t)
    (h1 : t ≤ a + δ) : ramp a b δ t = (t - a) / δ := by
  have e0 : 0 ≤ (t - a) / δ := div_nonneg (by linarith) hδ.le
  have e1 : (t - a) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
  have e2 : (t - a) / δ ≤ (b - t) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  simp only [ramp]
  rw [min_eq_left e2, max_eq_right e0, min_eq_right e1]

lemma ramp_eq_down {a b δ t : ℝ} (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a) (h0 : b - δ ≤ t)
    (h1 : t ≤ b) : ramp a b δ t = (b - t) / δ := by
  have e0 : 0 ≤ (b - t) / δ := div_nonneg (by linarith) hδ.le
  have e1 : (b - t) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
  have e2 : (b - t) / δ ≤ (t - a) / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
  simp only [ramp]
  rw [min_eq_right e2, max_eq_right e0, min_eq_right e1]


lemma int_up (V F : ℝ → Vec) (a δ : ℝ) (hδ : 0 < δ) (hVc : ContinuousOn V (Icc a (a + δ)))
    (hFc : ContinuousOn F (Icc a (a + δ))) (hD : ∀ t ∈ Ioo a (a + δ), HasDerivAt V (F t) t) :
    ∫ t in a..a + δ, ((t - a) / δ) • F t = V (a + δ) - (1 / δ) • ∫ t in a..a + δ, V t := by
  have hle : a ≤ a + δ := by linarith
  have hc : Continuous fun t : ℝ => (t - a) / δ := by fun_prop
  have hderiv : ∀ t ∈ Ioo a (a + δ), HasDerivAt (fun t => ((t - a) / δ) • V t)
      (((t - a) / δ) • F t + (1 / δ) • V t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (t - a) / δ) (1 / δ) t := by
      simpa using ((hasDerivAt_id t).sub_const a).div_const δ
    exact h1.smul (hD t ht)
  have hint1 : IntervalIntegrable (fun t => ((t - a) / δ) • F t) volume a (a + δ) :=
    (hc.continuousOn.smul hFc).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun t => (1 / δ) • V t) volume a (a + δ) :=
    ContinuousOn.intervalIntegrable_of_Icc hle (show ContinuousOn (fun t => (1 / δ) • V t) _ from hVc.const_smul (1 / δ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => ((t - a) / δ) • V t) hle (hc.continuousOn.smul hVc) hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_smul] at hftc
  have e1 : (a + δ - a) / δ = 1 := by field_simp; ring
  simp only [e1, sub_self, zero_div, one_smul, zero_smul, sub_zero] at hftc
  linear_combination (norm := module) hftc

lemma int_down (V F : ℝ → Vec) (b δ : ℝ) (hδ : 0 < δ) (hVc : ContinuousOn V (Icc (b - δ) b))
    (hFc : ContinuousOn F (Icc (b - δ) b)) (hD : ∀ t ∈ Ioo (b - δ) b, HasDerivAt V (F t) t) :
    ∫ t in b - δ..b, ((b - t) / δ) • F t = (1 / δ) • (∫ t in b - δ..b, V t) - V (b - δ) := by
  have hle : b - δ ≤ b := by linarith
  have hc : Continuous fun t : ℝ => (b - t) / δ := by fun_prop
  have hderiv : ∀ t ∈ Ioo (b - δ) b, HasDerivAt (fun t => ((b - t) / δ) • V t)
      (((b - t) / δ) • F t + (-(1 / δ)) • V t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ => (b - t) / δ) (-(1 / δ)) t := by
      have := ((hasDerivAt_id t).const_sub b).div_const δ
      simpa [neg_div] using this
    exact h1.smul (hD t ht)
  have hint1 : IntervalIntegrable (fun t => ((b - t) / δ) • F t) volume (b - δ) b :=
    (hc.continuousOn.smul hFc).intervalIntegrable_of_Icc hle
  have hint2 : IntervalIntegrable (fun t => (-(1 / δ)) • V t) volume (b - δ) b :=
    ContinuousOn.intervalIntegrable_of_Icc hle (show ContinuousOn (fun t => (-(1 / δ)) • V t) _ from hVc.const_smul (-(1 / δ)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => ((b - t) / δ) • V t) hle (hc.continuousOn.smul hVc) hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_smul] at hftc
  have e1 : (b - (b - δ)) / δ = 1 := by field_simp; ring
  simp only [e1, sub_self, zero_div, one_smul, zero_smul, zero_sub, neg_smul] at hftc
  linear_combination (norm := module) hftc

lemma ramp_integral (V F : ℝ → Vec) (T a b δ : ℝ) (hδ : 0 < δ) (h2δ : 2 * δ ≤ b - a)
    (ha : 0 ≤ a) (hbT : b ≤ T) (hVc : ContinuousOn V (Icc 0 T)) (hFc : ContinuousOn F (Icc 0 T))
    (hD : ∀ t ∈ Ioo 0 T, HasDerivAt V (F t) t) :
    ∫ t in Ioo 0 T, ramp a b δ t • F t =
      (1 / δ) • (∫ t in b - δ..b, V t) - (1 / δ) • ∫ t in a..a + δ, V t := by
  have hT : 0 ≤ T := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT]
  have hg : ContinuousOn (fun t => ramp a b δ t • F t) (Icc 0 T) :=
    (ramp_lip a b δ hδ).continuous.continuousOn.smul hFc
  have hii : ∀ x y, 0 ≤ x → x ≤ y → y ≤ T →
      IntervalIntegrable (fun t => ramp a b δ t • F t) volume x y := fun x y hx hxy hyT =>
    (hg.mono (Icc_subset_Icc hx hyT)).intervalIntegrable_of_Icc hxy
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 a le_rfl ha (by linarith))
      (hii a T ha (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hii a (a + δ) ha (by linarith) (by linarith))
      (hii (a + δ) T (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hii (a + δ) (b - δ) (by linarith) (by linarith) (by linarith))
      (hii (b - δ) T (by linarith) (by linarith) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hii (b - δ) b (by linarith) (by linarith) hbT) (hii b T (by linarith) hbT le_rfl)]
  have p1 : ∫ t in (0 : ℝ)..a, ramp a b δ t • F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : Vec))]
    · simp
    intro t ht
    rw [uIcc_of_le ha] at ht
    simp [ramp_eq_zero_left hδ ht.2]
  have p5 : ∫ t in b..T, ramp a b δ t • F t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : Vec))]
    · simp
    intro t ht
    rw [uIcc_of_le hbT] at ht
    simp [ramp_eq_zero_right hδ ht.1]
  have p3 : ∫ t in a + δ..b - δ, ramp a b δ t • F t = V (b - δ) - V (a + δ) := by
    rw [intervalIntegral.integral_congr (g := F)]
    · apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        (hVc.mono (Icc_subset_Icc (by linarith) (by linarith)))
      · intro t ht
        exact hD t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · exact (hFc.mono (Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc
          (by linarith)
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    simp [ramp_eq_one hδ ht.1 ht.2]
  have p2 : ∫ t in a..a + δ, ramp a b δ t • F t = V (a + δ) - (1 / δ) • ∫ t in a..a + δ, V t := by
    rw [intervalIntegral.integral_congr (g := fun t => ((t - a) / δ) • F t)]
    · apply int_up V F a δ hδ (hVc.mono (Icc_subset_Icc ha (by linarith)))
        (hFc.mono (Icc_subset_Icc ha (by linarith)))
      intro t ht
      exact hD t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    simp only [ramp_eq_up hδ h2δ ht.1 ht.2]
  have p4 : ∫ t in b - δ..b, ramp a b δ t • F t = (1 / δ) • (∫ t in b - δ..b, V t) - V (b - δ) := by
    rw [intervalIntegral.integral_congr (g := fun t => ((b - t) / δ) • F t)]
    · apply int_down V F b δ hδ (hVc.mono (Icc_subset_Icc (by linarith) hbT))
        (hFc.mono (Icc_subset_Icc (by linarith) hbT))
      intro t ht
      exact hD t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    simp only [ramp_eq_down hδ h2δ ht.1 ht.2]
  rw [p1, p2, p3, p4, p5]
  abel

lemma avg_err (V : ℝ → Vec) (x y δ K : ℝ) (hδ : 0 < δ) (hxy : y = x + δ)
    (hVc : ContinuousOn V (Icc x y)) (c : Vec)
    (hK : ∀ t ∈ Ioc x y, ‖c - V t‖ ≤ K) :
    ‖c - (1 / δ) • ∫ t in x..y, V t‖ ≤ K := by
  have hle : x ≤ y := by linarith
  have hint : IntervalIntegrable V volume x y := hVc.intervalIntegrable_of_Icc hle
  have e : c - (1 / δ) • ∫ t in x..y, V t = (1 / δ) • ∫ t in x..y, (c - V t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      intervalIntegral.integral_const, smul_sub, smul_smul, hxy]
    have : 1 / δ * (x + δ - x) = 1 := by field_simp; ring
    rw [this, one_smul]
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := y) (f := fun t => c - V t) (C := K) (fun t ht => by
      rw [uIoc_of_le hle] at ht
      exact hK t ht)
  rw [hxy, show |x + δ - x| = δ by rw [show x + δ - x = δ by ring, abs_of_pos hδ]] at hb
  calc 1 / δ * ‖∫ t in x..y, (c - V t)‖ ≤ 1 / δ * (K * δ) := by
        rw [hxy]; exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = K := by field_simp

set_option maxHeartbeats 1000000 in
theorem solution :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro V F T C M A P L q B hC hM hA hCM hCMA hCA hP hL hVc hFc hD hboot n a b w I ha hab hbT
    hqa hqr hmain
  have hq1 : ∀ t, 1 ≤ q t := fun t => by
    show 1 ≤ Real.sqrt (1 + ‖V t‖ ^ 2)
    have := Real.abs_le_sqrt (x := 1) (y := 1 + ‖V t‖ ^ 2) (by nlinarith [norm_nonneg (V t)])
    rwa [abs_one] at this
  have hVq : ∀ t, ‖V t‖ ≤ q t := fun t => by
    show ‖V t‖ ≤ Real.sqrt (1 + ‖V t‖ ^ 2)
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
  have hw : 0 < w := by positivity
  have hqa' := hqr a ⟨le_rfl, hab⟩
  have hqb' := hqr b ⟨hab, le_rfl⟩
  have hwP : 128 * w ≤ P := by linarith [hqa'.1]
  have hP0 : 0 < P := by linarith
  have hVb : ‖V b‖ ≤ 8 * w := (hVq b).trans hqb'.2
  have hVa : ‖V a‖ ≤ 8 * w := (hVq a).trans hqa'.2
  have hΔ : ‖V b - V a‖ ≤ 16 * w := (norm_sub_le _ _).trans (by linarith)
  have hI0 : 0 ≤ I := by simp only [I]; linarith
  have hL0 : 0 ≤ L := by linarith
  have hPLw : 0 ≤ P ^ 2 * L / w := by positivity
  have hX : 0 ≤ M * P * Real.sqrt I := by positivity
  have hY : 0 ≤ A * I * (P ^ 2 * L / w) := by positivity
  show ‖V b - V a‖ ≤ (M * P * Real.sqrt I + A * I * (P ^ 2 * L / w)) / 2
  by_cases hsm : 0 < I ∧ I ≤ 1 ∧ I ≤ (w / P) ^ 2
  · obtain ⟨hIpos, hI1, hIw⟩ := hsm
    set δ := I / 256 with hδdef
    have hδ : 0 < δ := by positivity
    have hIba : I = b - a := rfl
    have h2δ : 2 * δ ≤ b - a := by rw [← hIba]; linarith
    set ψ := VMRamp.ramp a b δ with hψ
    have hlip := VMRamp.ramp_lip a b δ hδ
    have hψb : ∀ t, |ψ t| ≤ 1 := fun t => by
      simp only [ψ, VMRamp.ramp]
      rw [abs_le]
      exact ⟨by linarith [le_min (show (0:ℝ) ≤ 1 by norm_num) (le_max_left 0 (min ((t - a) / δ) ((b - t) / δ)))],
        min_le_left _ _⟩
    have hout : ∀ t ∉ Icc a b, ψ t = 0 ∧ deriv ψ t = 0 := by
      intro t ht
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · refine ⟨VMRamp.ramp_eq_zero_left hδ ht.le, ?_⟩
        have hev : ψ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds ht] with s hs
          exact VMRamp.ramp_eq_zero_left hδ (le_of_lt hs)
        rw [hev.deriv_eq]; simp
      · refine ⟨VMRamp.ramp_eq_zero_right hδ ht.le, ?_⟩
        have hev : ψ =ᶠ[nhds t] fun _ => (0 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          exact VMRamp.ramp_eq_zero_right hδ (le_of_lt hs)
        rw [hev.deriv_eq]; simp
    have hder : ∀ t ∈ Icc a b, |deriv ψ t| ≤ 512 / I := by
      intro t _
      have := norm_deriv_le_of_lipschitz (x₀ := t) hlip
      rw [Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)] at this
      refine this.trans ?_
      rw [hδdef, div_div_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (by norm_num) hIpos.le
    have hψT : ψ T = 0 := VMRamp.ramp_eq_zero_right hδ hbT
    have hint := hmain hIpos hI1 hIw (by linarith) ψ ⟨_, hlip⟩ hψb hout hder hψT
    rw [VMRamp.ramp_integral V F T a b δ hδ h2δ ha hbT hVc hFc hD] at hint
    -- bootstrap on short subintervals
    set Bδ := M * P * Real.sqrt δ + A * δ * (P ^ 2 * L / w) with hBδ
    have hmonoB : ∀ J, 0 ≤ J → J ≤ δ → M * P * Real.sqrt J + A * J * (P ^ 2 * L / w) ≤ Bδ := by
      intro J hJ0 hJ
      have h1 : M * P * Real.sqrt J ≤ M * P * Real.sqrt δ :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ) (by positivity)
      have h2 : A * J * (P ^ 2 * L / w) ≤ A * δ * (P ^ 2 * L / w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJ (by linarith)) hPLw
      linarith
    have hEb : ‖V b - (1 / δ) • ∫ t in b - δ..b, V t‖ ≤ Bδ := by
      apply VMRamp.avg_err V (b - δ) b δ Bδ hδ (by ring)
        (hVc.mono (Icc_subset_Icc (by linarith) hbT))
      intro t ht
      have hb := hboot n t b (by linarith [ht.1]) ht.2 hbT
        (fun s hs => hqr s ⟨by linarith [ht.1, hs.1], hs.2⟩)
      exact hb.trans (hmonoB (b - t) (by linarith [ht.2]) (by linarith [ht.1]))
    have hEa : ‖V a - (1 / δ) • ∫ t in a..a + δ, V t‖ ≤ Bδ := by
      apply VMRamp.avg_err V a (a + δ) δ Bδ hδ rfl
        (hVc.mono (Icc_subset_Icc ha (by linarith)))
      intro t ht
      have hb := hboot n a t ha (by linarith [ht.1]) (by linarith [ht.2])
        (fun s hs => hqr s ⟨hs.1, by linarith [ht.2, hs.2]⟩)
      rw [norm_sub_rev]
      exact hb.trans (hmonoB (t - a) (by linarith [ht.1]) (by linarith [ht.2]))
    have hsplit : V b - V a = (V b - (1 / δ) • ∫ t in b - δ..b, V t)
        - (V a - (1 / δ) • ∫ t in a..a + δ, V t)
        + ((1 / δ) • (∫ t in b - δ..b, V t) - (1 / δ) • ∫ t in a..a + δ, V t) := by abel
    have hnorm : ‖V b - V a‖ ≤ 2 * Bδ +
        C * (P * Real.sqrt I + (M + Real.sqrt A) * I * P ^ 2 * L / w) := by
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      have := norm_sub_le (V b - (1 / δ) • ∫ t in b - δ..b, V t)
        (V a - (1 / δ) • ∫ t in a..a + δ, V t)
      linarith
    have hsq : Real.sqrt δ = Real.sqrt I / 16 := by
      rw [hδdef, show I / 256 = (1 / 16) ^ 2 * I by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by norm_num)]
      ring
    have hsA : 16 * C ≤ Real.sqrt A :=
      (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
    have hA0 : 0 ≤ A := by linarith
    have hCsA : C * Real.sqrt A ≤ A / 16 := by
      have := Real.mul_self_sqrt hA0
      nlinarith [Real.sqrt_nonneg A]
    set Xv := P * Real.sqrt I with hXv
    set Yv := I * (P ^ 2 * L / w) with hYv
    have hX0 : 0 ≤ Xv := by positivity
    have hY0 : 0 ≤ Yv := by positivity
    have e1 : (M + Real.sqrt A) * I * P ^ 2 * L / w = (M + Real.sqrt A) * Yv := by
      rw [hYv]; ring
    have hCX : C * Xv ≤ M / 8 * Xv := mul_le_mul_of_nonneg_right (by linarith) hX0
    have hCMY : C * M * Yv ≤ A / 16 * Yv := mul_le_mul_of_nonneg_right (by linarith) hY0
    have hCAY : C * Real.sqrt A * Yv ≤ A / 16 * Yv := mul_le_mul_of_nonneg_right hCsA hY0
    have hBδ' : Bδ = M * Xv / 16 + A * Yv / 256 := by
      rw [hBδ, hsq, hXv, hYv, hδdef]; ring
    rw [e1, hBδ'] at hnorm
    have goal_eq : (M * P * Real.sqrt I + A * I * (P ^ 2 * L / w)) / 2 = (M * Xv + A * Yv) / 2 := by
      rw [hXv, hYv]; ring
    rw [goal_eq]
    have hexp : C * (Xv + (M + Real.sqrt A) * Yv) = C * Xv + C * M * Yv + C * Real.sqrt A * Yv := by
      ring
    have hMX : 0 ≤ M * Xv := by positivity
    have hAY : 0 ≤ A * Yv := by positivity
    rw [hexp] at hnorm
    linarith
  · push Not at hsm
    rcases eq_or_lt_of_le hI0 with h0 | hpos
    · have hba : b = a := by simp only [I] at h0; linarith
      rw [hba, sub_self, norm_zero]
      linarith
    · have hwP1 : w / P ≤ 1 / 128 := by rw [div_le_iff₀ hP0]; linarith
      have hwP0 : 0 ≤ w / P := by positivity
      have hbig : (w / P) ^ 2 ≤ I := by
        by_cases hI1 : I ≤ 1
        · exact (hsm hpos hI1).le
        · nlinarith
      have hsI : w / P ≤ Real.sqrt I :=
        (le_abs_self _).trans (Real.abs_le_sqrt hbig)
      have hPs : w ≤ P * Real.sqrt I := by
        rw [div_le_iff₀ hP0] at hsI; linarith
      have : 32 * w ≤ M * P * Real.sqrt I := by
        rw [mul_assoc]; nlinarith
      linarith

end OMA.VMRamp

theorem OMA.solution :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 :=
  OMA.VMRamp.solution
