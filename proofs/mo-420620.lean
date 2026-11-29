import OMAStatements.S_mo_420620

namespace GaussianRigidity

open Function Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private noncomputable abbrev gaussian : Measure ℝ := gaussianReal 0 1

private noncomputable abbrev density : ℝ → ℝ := gaussianPDFReal 0 1

private theorem density_pos (x : ℝ) : 0 < density x :=
  gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem density_continuous : Continuous density := by
  unfold density
  rw [gaussianPDFReal_def]
  fun_prop

private theorem density_le (x : ℝ) : density x ≤ density 0 := by
  unfold density
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, zero_pow (by decide : 2 ≠ 0), neg_zero,
    zero_div, Real.exp_zero, mul_one]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)

private theorem gaussian_real_apply (s : Set ℝ) :
    gaussian.real s = ∫ x in s, density x := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero s, ENNReal.toReal_ofReal]
  exact integral_nonneg fun x => (density_pos x).le

private theorem integral_const_Icc (a b c : ℝ) (hab : a ≤ b) :
    (∫ _ : ℝ in Icc a b, c) = (b - a) * c := by
  rw [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hab, smul_eq_mul]

private theorem mass_Icc_ge (a b c : ℝ) (hab : a ≤ b) (hc : ∀ x ∈ Icc a b, c ≤ density x) :
    (b - a) * c ≤ gaussian.real (Icc a b) := by
  rw [← integral_const_Icc a b c hab, gaussian_real_apply]
  refine setIntegral_mono_on ?_ (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hc
  exact integrableOn_const (measure_Icc_lt_top.ne)

private theorem mass_Icc_le (a b : ℝ) (hab : a ≤ b) :
    gaussian.real (Icc a b) ≤ (b - a) * density 0 := by
  rw [← integral_const_Icc a b (density 0) hab, gaussian_real_apply]
  refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn ?_
    measurableSet_Icc (fun x _ => density_le x)
  exact integrableOn_const (measure_Icc_lt_top.ne)

/-- A zero derivative would send an interval into one with too little Gaussian mass.
The local interval argument is due to zhoraster in the MathOverflow comments. -/
private theorem derivative_ne_zero {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmap : gaussian.map f = gaussian) (x : ℝ) : deriv f x ≠ 0 := by
  intro hz
  let c := density x / 2
  let ε := c / (2 * density 0)
  have hc : 0 < c := by dsimp [c]; linarith [density_pos x]
  have hε : 0 < ε := div_pos hc (mul_pos (by norm_num) (density_pos 0))
  have hscale : (2 * density 0) * ε = c := by
    exact mul_div_cancel₀ _ (ne_of_gt (mul_pos (by norm_num) (density_pos 0)))
  have hp : c < density x := by dsimp [c]; linarith [density_pos x]
  have hd : ∀ᶠ y in 𝓝 x, c < density y :=
    (isOpen_lt continuous_const density_continuous).mem_nhds hp
  have hder : HasDerivAt f 0 x := hz ▸ (hf x).hasDerivAt
  have hsmall : ∀ᶠ y in 𝓝 x, ‖f y - f x‖ ≤ ε * ‖y - x‖ := by
    have h := hasDerivAt_iff_isLittleO.mp hder
    simpa using h.bound hε
  obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hd.and hsmall)
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hlt : r < δ := by dsimp [r]; linarith
  have hlocal : ∀ y ∈ Icc (x - r) (x + r),
      c ≤ density y ∧ |f y - f x| ≤ ε * r := by
    intro y hy
    have hy' : |y - x| ≤ r := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
    obtain ⟨hl, hs⟩ := hnear (by rw [Real.dist_eq]; exact hy'.trans_lt hlt)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hs
    exact ⟨hl.le, hs.trans (mul_le_mul_of_nonneg_left hy' hε.le)⟩
  have hincl : Icc (x - r) (x + r) ⊆ f ⁻¹' Icc (f x - ε * r) (f x + ε * r) := by
    intro y hy
    have hh := abs_le.mp (hlocal y hy).2
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hmass : gaussian (Icc (x - r) (x + r)) ≤
      gaussian (Icc (f x - ε * r) (f x + ε * r)) := by
    have h := measure_mono (μ := gaussian) hincl
    rwa [← Measure.map_apply hf.continuous.measurable measurableSet_Icc, hmap] at h
  have hmass' := ENNReal.toReal_mono (measure_ne_top gaussian _) hmass
  have hleft := mass_Icc_ge (x - r) (x + r) c (by linarith) (fun y hy => (hlocal y hy).1)
  have hright := mass_Icc_le (f x - ε * r) (f x + ε * r)
    (by linarith [mul_nonneg hε.le hr.le])
  have hcomp : 2 * r * c ≤ 2 * (ε * r) * density 0 := by
    calc
      2 * r * c = ((x + r) - (x - r)) * c := by ring
      _ ≤ ((f x + ε * r) - (f x - ε * r)) * density 0 :=
        hleft.trans (hmass'.trans hright)
      _ = 2 * (ε * r) * density 0 := by ring
  have hcancel : 2 * (ε * r) * density 0 = r * c := by
    calc
      _ = r * ((2 * density 0) * ε) := by ring
      _ = _ := by rw [hscale]
  rw [hcancel] at hcomp
  nlinarith [mul_pos hr hc]

private theorem cdf_strict : StrictMono (fun x : ℝ => gaussian (Iic x)) := by
  intro a b hab
  have hpos : 0 < gaussian (Ioc a b) := by
    refine pos_iff_ne_zero.mpr fun h => ?_
    have hvol := (gaussianReal_absolutelyContinuous' 0 one_ne_zero) h
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol
    linarith
  change gaussian (Iic a) < gaussian (Iic b)
  rw [← Iic_union_Ioc_eq_Iic hab.le, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  exact ENNReal.lt_add_right (measure_ne_top gaussian _) hpos.ne'

private theorem mono_identity {f : ℝ → ℝ} (hf : Measurable f) (hmono : StrictMono f)
    (hmap : gaussian.map f = gaussian) (x : ℝ) : f x = x := by
  have hp : f ⁻¹' Iic (f x) = Iic x := by
    ext y
    exact hmono.le_iff_le
  apply cdf_strict.injective
  change gaussian (Iic (f x)) = gaussian (Iic x)
  calc
    gaussian (Iic (f x)) = (gaussian.map f) (Iic (f x)) := by rw [hmap]
    _ = gaussian (Iic x) := by rw [Measure.map_apply hf measurableSet_Iic, hp]

private theorem classification {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hmap : gaussian.map f = gaussian) : (∀ x, f x = x) ∨ (∀ x, f x = -x) := by
  have hn := derivative_ne_zero hf hmap
  have hinj : Injective f := by
    intro a b hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hlt hf.continuous.continuousOn hab
      exact (hn x hx).elim
    · exact heq
    · obtain ⟨x, _, hx⟩ := exists_deriv_eq_zero hgt hf.continuous.continuousOn hab.symm
      exact (hn x hx).elim
  rcases hf.continuous.strictMono_of_inj hinj with hmono | hanti
  · exact Or.inl (mono_identity hf.continuous.measurable hmono hmap)
  · let g := fun x => -f x
    have hg : Measurable g := hf.continuous.measurable.neg
    have hgmono : StrictMono g := fun _ _ h => neg_lt_neg (hanti h)
    have hgmap : gaussian.map g = gaussian := by
      change gaussian.map ((fun t : ℝ => -t) ∘ f) = gaussian
      rw [← Measure.map_map measurable_neg hf.continuous.measurable, hmap]
      simpa only [gaussian, neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
    exact Or.inr fun x => neg_eq_iff_eq_neg.mp (mono_identity hg hgmono hgmap x)

end GaussianRigidity

theorem OMA.solution : type_of% @OMA.S_mo_420620.main := by
  intro f hf hmap
  exact GaussianRigidity.classification hf hmap
