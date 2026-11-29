import OMAReductions.R_arxiv_2409_19103_R1_H1_R1_H1_R1

namespace OMA.P_arxiv_2409_19103_H3

open Set Function Metric Bornology Filter MeasureTheory
open scoped Topology

lemma zero_of_bound {a B T : ℝ} (ha : 0 ≤ a) (h : ∀ t : ℝ, T ≤ t → a * t ≤ B) : a = 0 := by
  by_contra hne
  have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  set t := max T ((|B| + 1) / a)
  have h1 := h t (le_max_left _ _)
  have h2 : (|B| + 1) / a ≤ t := le_max_right _ _
  have h3 : |B| + 1 ≤ a * t := by
    rw [div_le_iff₀ hpos] at h2
    linarith
  linarith [le_abs_self B]

lemma rigid (D : Set ℂ) (f : ℂ → ℂ) (R : ℝ) (hD : IsOpen D) (hDc : IsPreconnected D)
    (hf : DifferentiableOn ℂ f D) (hball : (closedBall 0 R)ᶜ ⊆ D)
    (hO : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹))
    (z0 : ℂ) (ε : ℝ) (hε : 0 < ε) (hsub : ball z0 ε ⊆ D)
    (hnorm : ∀ z ∈ ball z0 ε, ‖deriv f z‖ = 1) : ∀ z ∈ D, f z = z := by
  have hz0 : z0 ∈ D := hsub (mem_ball_self hε)
  have hd : DifferentiableOn ℂ (deriv f) D := hf.deriv hD
  set κ := deriv f z0 with hκ
  -- derivative constant on the small ball
  have hconst : EqOn (deriv f) (const ℂ κ) (ball z0 ε) := by
    apply Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball z0 ε).isPreconnected
      isOpen_ball (hd.mono hsub) (mem_ball_self hε)
    intro z hz
    simp only [mem_setOf_eq, comp_apply]
    rw [hnorm z hz, hnorm z0 (mem_ball_self hε)]
  -- derivative constant on D
  have hconstD : EqOn (deriv f) (fun _ => κ) D := by
    have ha : AnalyticOnNhd ℂ (deriv f) D := hd.analyticOnNhd hD
    have hb : AnalyticOnNhd ℂ (fun _ : ℂ => κ) D := fun z _ => analyticAt_const
    refine ha.eqOn_of_preconnected_of_eventuallyEq hb hDc hz0 ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hε)] with z hz
    exact hconst hz
  -- f z = κ z + d on D
  have hg : DifferentiableOn ℂ (fun z => f z - κ * z) D :=
    hf.sub ((differentiableOn_id.const_mul κ))
  have hg' : EqOn (deriv (fun z => f z - κ * z)) 0 D := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      ((hf z hz).differentiableAt (hD.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fun z => f z - κ * z) (deriv f z - κ * 1) z :=
      h1.sub ((hasDerivAt_id z).const_mul κ)
    rw [h2.deriv, hconstD hz]
    simp
  set d := f z0 - κ * z0 with hd'
  have hlin : ∀ z ∈ D, f z = κ * z + d := by
    intro z hz
    have := hD.is_const_of_deriv_eq_zero hDc hg hg' hz hz0
    rw [hd']
    linear_combination this
  -- use the asymptotics
  obtain ⟨C, hC⟩ := hO.bound
  obtain ⟨M, -, hM⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.mp hC
  set T : ℝ := max (max M R) 1 + 1 with hT
  have key : ∀ t : ℝ, T ≤ t → ‖(κ - 1) * t + d‖ * t ≤ |C| := by
    intro t ht
    have hMt : M < t := by
      have := le_max_left M R
      have := le_max_left (max M R) 1
      linarith
    have hRt : R < t := by
      have := le_max_right M R
      have := le_max_left (max M R) 1
      linarith
    have ht1 : 1 < t := by
      have := le_max_right (max M R) 1
      linarith
    have hnt : ‖(t : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hz : (t : ℂ) ∈ (closedBall (0 : ℂ) M)ᶜ := by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, hnt, not_le]
      exact hMt
    have hzD : (t : ℂ) ∈ D := hball (by
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, hnt, not_le]
      exact hRt)
    have hb := hM hz
    rw [hlin _ hzD, norm_inv, hnt] at hb
    have e : κ * (t : ℂ) + d - t = (κ - 1) * t + d := by ring
    rw [e] at hb
    have htpos : 0 < t := by linarith
    have : ‖(κ - 1) * t + d‖ * t ≤ C := by
      calc ‖(κ - 1) * t + d‖ * t ≤ C * t⁻¹ * t := by
              exact mul_le_mul_of_nonneg_right hb htpos.le
        _ = C := by field_simp
    exact this.trans (le_abs_self C)
  have hκ1 : κ = 1 := by
    have h0 : ‖κ - 1‖ = 0 := by
      refine zero_of_bound (norm_nonneg _) (B := 2 * |C|) (T := T) fun t ht => ?_
      have hT1 : 1 ≤ T := by
        have := le_max_right (max M R) 1
        linarith
      have ht1 : 1 ≤ t := hT1.trans ht
      have k1 := key t ht
      have k2 := key (2 * t) (by linarith)
      have l1 : ‖(κ - 1) * t + d‖ ≤ |C| :=
        le_trans (le_mul_of_one_le_right (norm_nonneg _) ht1) k1
      have l2 : ‖(κ - 1) * ((2 * t : ℝ) : ℂ) + d‖ ≤ |C| :=
        le_trans (le_mul_of_one_le_right (norm_nonneg _) (by linarith)) k2
      have e : (κ - 1) * (t : ℂ) = ((κ - 1) * ((2 * t : ℝ) : ℂ) + d) - ((κ - 1) * t + d) := by
        push_cast
        ring
      have hnt : ‖(t : ℂ)‖ = t := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      calc ‖κ - 1‖ * t = ‖((κ - 1) * ((2 * t : ℝ) : ℂ) + d) - ((κ - 1) * t + d)‖ := by
            rw [← e, norm_mul, hnt]
        _ ≤ ‖(κ - 1) * ((2 * t : ℝ) : ℂ) + d‖ + ‖(κ - 1) * t + d‖ := norm_sub_le _ _
        _ ≤ 2 * |C| := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hd0 : d = 0 := by
    have h0 : ‖d‖ = 0 := by
      refine zero_of_bound (norm_nonneg _) (B := |C|) (T := T) fun t ht => ?_
      have := key t ht
      rw [hκ1, sub_self, zero_mul, zero_add] at this
      exact this
    exact norm_eq_zero.mp h0
  intro z hz
  rw [hlin z hz, hκ1, hd0]
  ring

lemma ball_vol (c : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    volume (ball c r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [Complex.volume_ball, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_coe_nnreal,
    NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity), mul_comm]

lemma toReal_ineq {I : Type} {x : ENNReal} {g : I → ℝ} {c : ℝ} (hg : ∀ j, 0 ≤ g j) (hc : 0 ≤ c)
    (h : x + ∑' j, ENNReal.ofReal (g j) ≤ ENNReal.ofReal c) :
    x.toReal + ∑' j, g j ≤ c ∧ Summable g ∧ x ≠ ⊤ := by
  have hx : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_self_add h)
  have hsum : ∑' j, ENNReal.ofReal (g j) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans le_add_self h)
  have hs := ENNReal.summable_toReal hsum
  simp only [ENNReal.toReal_ofReal (hg _)] at hs
  refine ⟨?_, hs, hx⟩
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_add hx hsum, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal hc] at this
  simpa only [ENNReal.toReal_ofReal (hg _)] using this

theorem h3main (I : Type) [Countable I] (a b : I → ℂ) (r s : I → ℝ) (R : ℝ) (D : Set ℂ)
    (f : ℂ → ℂ) (hR : 0 < R) (hO : (fun z : ℂ => f z - z) =O[cobounded ℂ] (fun z : ℂ => z⁻¹))
    (hvol : volume ((f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ) ≤ ENNReal.ofReal (Real.pi * R ^ 2))
    (h : IsOpen D ∧ IsPreconnected D ∧ DifferentiableOn ℂ f D ∧ InjOn f D ∧
      (closedBall 0 R)ᶜ ⊆ D ∧ (D ∩ ball 0 R).Nonempty ∧
      (∀ j, 0 ≤ r j) ∧ (∀ j, 0 ≤ s j) ∧
      Pairwise (Disjoint on fun j => ball (a j) (r j)) ∧ (∀ j, Disjoint D (ball (a j) (r j))) ∧
      (∀ j, ball (a j) (r j) ⊆ ball 0 R) ∧ Pairwise (Disjoint on fun j => ball (b j) (s j)) ∧
      (∀ j, Disjoint (f '' D) (ball (b j) (s j))) ∧
      ∀ S : Finset I, 2 * (Real.pi * R ^ 2) ≤ 2 * (∫ z in D ∩ ball 0 R, ‖deriv f z‖) +
        2 * Real.pi * (∑ j ∈ S, r j * s j) + 16 * (∑' j : {j // j ∉ S}, r j * s j)) :
    ∀ z ∈ D, f z = z := by
  obtain ⟨hD, hDc, hf, hinj, hball, hne, hr, hs, hda, hDa, hab, hdb, hfb, hS⟩ := h
  set U := D ∩ ball (0 : ℂ) R with hUdef
  have hUo : IsOpen U := hD.inter isOpen_ball
  have hUm : MeasurableSet U := hUo.measurableSet
  have hUD : U ⊆ D := inter_subset_left
  have hder : ∀ z ∈ U, HasFDerivWithinAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) U z := by
    intro z hz
    have h1 : HasDerivAt f (deriv f z) z :=
      ((hf z (hUD hz)).differentiableAt (hD.mem_nhds (hUD hz))).hasDerivAt
    exact (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hdet : ∀ z, ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars
      ℝ).det = ‖deriv f z‖ ^ 2 := fun z => by
    simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
      Complex.normSq_eq_norm_sq]
  have harea : ∫⁻ z in U, ENNReal.ofReal (‖deriv f z‖ ^ 2) = volume (f '' U) := by
    have := lintegral_abs_det_fderiv_eq_addHaar_image volume hUm hder (hinj.mono hUD)
    simpa [hdet] using this
  have hBa_m : MeasurableSet (⋃ j, ball (a j) (r j)) :=
    MeasurableSet.iUnion fun j => measurableSet_ball
  have hBb_m : MeasurableSet (⋃ j, ball (b j) (s j)) :=
    MeasurableSet.iUnion fun j => measurableSet_ball
  have hE1 : volume U + ∑' j, volume (ball (a j) (r j)) ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
    have hdisj : Disjoint U (⋃ j, ball (a j) (r j)) := by
      rw [disjoint_iUnion_right]
      intro j
      exact (hDa j).mono_left hUD
    rw [← measure_iUnion hda (fun j => measurableSet_ball), ← measure_union hdisj hBa_m]
    calc volume (U ∪ ⋃ j, ball (a j) (r j)) ≤ volume (ball (0 : ℂ) R) :=
          measure_mono (union_subset inter_subset_right (iUnion_subset hab))
      _ = _ := ball_vol 0 R hR.le
  have hW : f '' U ⊆ (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ := by
    rintro y ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have : w = z := hinj (hball hw) (hUD hz) hwz
    subst this
    exact hw (ball_subset_closedBall hz.2)
  have hWb : ∀ j, ball (b j) (s j) ⊆ (f '' (closedBall (0 : ℂ) R)ᶜ)ᶜ := by
    rintro j y hy ⟨w, hw, rfl⟩
    exact Set.disjoint_left.mp (hfb j) ⟨w, hball hw, rfl⟩ hy
  have hE2 : volume (f '' U) + ∑' j, volume (ball (b j) (s j)) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    have hdisj : Disjoint (f '' U) (⋃ j, ball (b j) (s j)) := by
      rw [disjoint_iUnion_right]
      intro j
      exact (hfb j).mono_left (Set.image_mono hUD)
    rw [← measure_iUnion hdb (fun j => measurableSet_ball), ← measure_union hdisj hBb_m]
    exact (measure_mono (union_subset hW (iUnion_subset hWb))).trans hvol
  simp only [fun j => ball_vol (a j) (r j) (hr j), fun j => ball_vol (b j) (s j) (hs j)] at hE1 hE2
  obtain ⟨hA1, hsr, hUfin⟩ := toReal_ineq (fun j => by positivity) (by positivity) hE1
  obtain ⟨hA2, hss, hfUfin⟩ := toReal_ineq (fun j => by positivity) (by positivity) hE2
  set A := (volume U).toReal with hA
  set A' := (volume (f '' U)).toReal with hA'
  -- integrability
  have hdc : ContinuousOn (deriv f) U := ((hf.deriv hD).mono hUD).continuousOn
  have hgm : AEStronglyMeasurable (fun z => ‖deriv f z‖ ^ 2) (volume.restrict U) :=
    ((continuous_norm.comp_continuousOn hdc).pow 2).aestronglyMeasurable hUm
  have hnm : AEStronglyMeasurable (fun z => ‖deriv f z‖) (volume.restrict U) :=
    (continuous_norm.comp_continuousOn hdc).aestronglyMeasurable hUm
  have hg0 : 0 ≤ᵐ[volume.restrict U] fun z => ‖deriv f z‖ ^ 2 :=
    Eventually.of_forall fun z => by positivity
  have hgint : IntegrableOn (fun z => ‖deriv f z‖ ^ 2) U := by
    refine ⟨hgm, (hasFiniteIntegral_iff_ofReal hg0).2 ?_⟩
    rw [harea]
    exact lt_top_iff_ne_top.mpr hfUfin
  have hgA' : ∫ z in U, ‖deriv f z‖ ^ 2 = A' := by
    rw [integral_eq_lintegral_of_nonneg_ae hg0 hgm, harea]
  have h1int : IntegrableOn (fun _ : ℂ => (1 : ℝ)) U :=
    integrableOn_const hUfin
  have hnint : IntegrableOn (fun z => ‖deriv f z‖) U := by
    refine Integrable.mono' ((h1int.add hgint).div_const 2) hnm ?_
    filter_upwards with z
    rw [norm_norm]
    show ‖deriv f z‖ ≤ (1 + ‖deriv f z‖ ^ 2) / 2
    nlinarith [sq_nonneg (‖deriv f z‖ - 1)]
  have hJint : IntegrableOn (fun z => (1 - ‖deriv f z‖) ^ 2) U := by
    have e : (fun z => (1 - ‖deriv f z‖) ^ 2) =
        fun z => (1 : ℝ) + ‖deriv f z‖ ^ 2 - 2 * ‖deriv f z‖ := by
      funext z
      ring
    rw [e]
    exact (h1int.add hgint).sub (hnint.const_mul 2)
  set J := ∫ z in U, (1 - ‖deriv f z‖) ^ 2 with hJ
  have hJeq : J = A + A' - 2 * ∫ z in U, ‖deriv f z‖ := by
    have e : (fun z => (1 - ‖deriv f z‖) ^ 2) =
        fun z => (1 : ℝ) + ‖deriv f z‖ ^ 2 - 2 * ‖deriv f z‖ := by
      funext z
      ring
    have i1 : IntegrableOn (fun z => (1 : ℝ) + ‖deriv f z‖ ^ 2) U := h1int.add hgint
    have i2 : IntegrableOn (fun z => 2 * ‖deriv f z‖) U := hnint.const_mul 2
    rw [hJ, e, integral_sub i1 i2, integral_add h1int hgint,
      integral_const_mul, hgA', setIntegral_const]
    simp [Measure.real, hA]
  -- summability
  have hr2 : Summable fun j => r j ^ 2 := by
    have := hsr.mul_left (1 / Real.pi)
    refine this.congr fun j => ?_
    field_simp
  have hs2 : Summable fun j => s j ^ 2 := by
    have := hss.mul_left (1 / Real.pi)
    refine this.congr fun j => ?_
    field_simp
  have hrs : Summable fun j => r j * s j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hr j) (hs j))
      (fun j => by nlinarith [sq_nonneg (r j - s j)]) ((hr2.add hs2).div_const 2)
  have hJS : ∀ S : Finset I, J ≤ 16 * ∑' j : {j // j ∉ S}, r j * s j := by
    intro S
    have h1 := hS S
    have hsum : 2 * Real.pi * (∑ j ∈ S, r j * s j) ≤
        Real.pi * ∑' j, r j ^ 2 + Real.pi * ∑' j, s j ^ 2 := by
      have e1 : ∑ j ∈ S, r j * s j ≤ (∑ j ∈ S, r j ^ 2 + ∑ j ∈ S, s j ^ 2) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (r j - s j)]
      have e2 : ∑ j ∈ S, r j ^ 2 ≤ ∑' j, r j ^ 2 :=
        hr2.sum_le_tsum S (fun j _ => sq_nonneg _)
      have e3 : ∑ j ∈ S, s j ^ 2 ≤ ∑' j, s j ^ 2 :=
        hs2.sum_le_tsum S (fun j _ => sq_nonneg _)
      have hpi := Real.pi_pos
      nlinarith
    have t1 : ∑' j, Real.pi * r j ^ 2 = Real.pi * ∑' j, r j ^ 2 := tsum_mul_left
    have t2 : ∑' j, Real.pi * s j ^ 2 = Real.pi * ∑' j, s j ^ 2 := tsum_mul_left
    rw [t1] at hA1
    rw [t2] at hA2
    linarith
  have hJle : J ≤ 0 := by
    have ht := (tendsto_tsum_compl_atTop_zero (fun j => r j * s j)).const_mul 16
    rw [mul_zero] at ht
    exact ge_of_tendsto' ht hJS
  have hJ0 : J = 0 := le_antisymm hJle (setIntegral_nonneg hUm fun z _ => sq_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun z => sq_nonneg (1 - ‖deriv f z‖)) hJint).1 hJ0
  have heq := Measure.eqOn_open_of_ae_eq hae hUo
    (((continuous_const.continuousOn).sub (continuous_norm.comp_continuousOn hdc)).pow 2)
    continuousOn_const
  have hn1 : ∀ z ∈ U, ‖deriv f z‖ = 1 := by
    intro z hz
    have := heq hz
    simp only [Pi.zero_apply] at this
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
    linarith
  obtain ⟨z0, hz0⟩ := hne
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo z0 hz0
  exact rigid D f R hD hDc hf hball hO z0 ε hε (hεU.trans hUD) fun z hz => hn1 z (hεU hz)

end OMA.P_arxiv_2409_19103_H3

theorem OMA.solution : OMA.R_arxiv_2409_19103_R1_H1_R1_H1_R1.H3 := by
  intro I _ a b r s R D f hR hO hvol h
  exact OMA.P_arxiv_2409_19103_H3.h3main I a b r s R D f hR hO hvol h
