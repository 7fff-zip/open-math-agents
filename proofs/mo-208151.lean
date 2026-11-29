import OMAStatements.S_mo_208151

open OMA.S_mo_208151 MeasureTheory Filter
open scoped Topology

private theorem measurableBox : Measurable boxResponse := by
  unfold boxResponse
  apply Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const
  fun_prop

private theorem measurableApprox (m : ℕ) : Measurable (fHat m) := by
  have hphi : Measurable (phiHat m) := measurableBox.pow_const _
  have he : Measurable (periodizedEnergy m) := by
    apply Measurable.tsum
    intro l
    exact ((hphi.comp (measurable_id.add measurable_const)).norm).pow_const 2
  exact hphi.div (Complex.continuous_ofReal.measurable.comp he)

private theorem phase (m : ℕ) (x : ℝ) :
    (fHat (m + 1) x).re * (boxResponse x * fHat m x).im =
      (fHat (m + 1) x).im * (boxResponse x * fHat m x).re := by
  unfold fHat phiHat
  rw [pow_succ' (boxResponse x) (m + 1), ← mul_div_assoc]
  simp only [Complex.div_ofReal_re, Complex.div_ofReal_im]
  ring

private theorem nonreal {x : ℝ} (hx : x ∈ Set.Ioo 0 Real.pi) : (boxResponse x).im ≠ 0 := by
  have hc : Real.cos x < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hx.2.le hx.1
  have he : (boxResponse x).im = (Real.cos x - 1) / x := by
    rw [boxResponse, if_neg hx.1.ne', div_mul_eq_div_div, Complex.div_ofReal_im,
      Complex.div_I, Complex.neg_im, Complex.mul_I_im, Complex.sub_re,
      Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.cos_neg, neg_div_neg_eq]
  rw [he]
  exact div_ne_zero (sub_ne_zero.mpr hc.ne) hx.1.ne'

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208151.main) := by
  intro h
  have hb : Measurable band := measurable_const.indicator measurableSet_Icc
  have hm := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0)
    (fun m => (measurableApprox m).aestronglyMeasurable) hb.aestronglyMeasurable h
  obtain ⟨s, hs, h0⟩ := hm.exists_seq_tendsto_ae
  have hnext := (hm.comp (tendsto_add_atTop_nat 1)).comp hs.tendsto_atTop
  obtain ⟨t, ht, h1⟩ := hnext.exists_seq_tendsto_ae
  have hpos : volume (Set.Ioo 0 Real.pi) ≠ 0 := by simp [Real.volume_Ioo, Real.pi_pos]
  obtain ⟨x, hx, hzero, hone⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (h0.and h1))
  have hxband : band x = 1 := by
    apply Set.indicator_of_mem
    exact ⟨le_trans (neg_nonpos.mpr Real.pi_pos.le) hx.1.le, hx.2.le⟩
  rw [hxband] at hzero hone
  have hprev : Tendsto (fun i => boxResponse x * fHat (s (t i)) x) atTop (𝓝 (boxResponse x)) := by
    simpa using (hzero.comp ht.tendsto_atTop).const_mul (boxResponse x)
  change Tendsto (fun i => fHat (s (t i) + 1) x) atTop (𝓝 1) at hone
  have hleft := (Complex.continuous_re.continuousAt.tendsto.comp hone).mul
    (Complex.continuous_im.continuousAt.tendsto.comp hprev)
  have hright := (Complex.continuous_im.continuousAt.tendsto.comp hone).mul
    (Complex.continuous_re.continuousAt.tendsto.comp hprev)
  have heq := tendsto_nhds_unique_of_eventuallyEq hleft hright
    (Eventually.of_forall (fun i => phase (s (t i)) x))
  exact nonreal hx (by simpa using heq)
