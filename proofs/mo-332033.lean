import OMAStatements.S_mo_332033
import Mathlib

namespace OMA.P332033

open Filter Topology OMA.S_mo_332033

/-- The real part of a function, as a complex valued function. -/
noncomputable def reC (g : C(Circle, ℂ)) : C(Circle, ℂ) := ⟨fun x => ((g x).re : ℂ), by fun_prop⟩

/-- The imaginary part of a function, as a complex valued function. -/
noncomputable def imC (g : C(Circle, ℂ)) : C(Circle, ℂ) := ⟨fun x => ((g x).im : ℂ), by fun_prop⟩

@[simp] theorem reC_apply (g : C(Circle, ℂ)) (x : Circle) : reC g x = ((g x).re : ℂ) := rfl
@[simp] theorem imC_apply (g : C(Circle, ℂ)) (x : Circle) : imC g x = ((g x).im : ℂ) := rfl
@[simp] theorem zfun_apply (x : Circle) : zfun x = (x : ℂ) := rfl

theorem decomp (g : C(Circle, ℂ)) : g = reC g + Complex.I • imC g := by
  ext x
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, reC_apply, imC_apply,
    smul_eq_mul]
  rw [mul_comm]
  exact (Complex.re_add_im (g x)).symm

theorem real_of_real {T : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ)} (hT : IsPositiveOp T)
    (f : C(Circle, ℂ)) (hf : ∀ x, (f x).im = 0) (x : Circle) : (T f x).im = 0 := by
  have h1 := hT 1 (fun y => by simp) x
  have h2 := hT (((‖f‖ : ℝ) : ℂ) • 1 - f) (fun y => by
    have hy : ‖f y‖ ≤ ‖f‖ := f.norm_coe_le_norm y
    have hre : (f y).re ≤ ‖f y‖ := Complex.re_le_norm (f y)
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, hf y]
    constructor <;> linarith) x
  have : T (((‖f‖ : ℝ) : ℂ) • 1 - f) x = ((‖f‖ : ℝ) : ℂ) * T 1 x - T f x := by
    simp [map_sub]
  rw [this] at h2
  have := h2.2
  simp only [Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h1.2] at this
  linarith

theorem re_mono {T : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ)} (hT : IsPositiveOp T)
    (f g : C(Circle, ℂ)) (hf : ∀ x, (f x).im = 0) (hg : ∀ x, (g x).im = 0)
    (hle : ∀ x, (f x).re ≤ (g x).re) (x : Circle) : (T f x).re ≤ (T g x).re := by
  have := (hT (g - f) (fun y => by
    simp only [ContinuousMap.sub_apply, Complex.sub_re, Complex.sub_im, hf y, hg y]
    constructor <;> linarith [hle y]) x).1
  rw [map_sub, ContinuousMap.sub_apply, Complex.sub_re] at this
  linarith

/-- The function w ↦ |w - z|^2, written with the test functions. -/
noncomputable def phi (z : Circle) : C(Circle, ℂ) :=
  (2 : ℂ) • 1 - ((2 * (z : ℂ).re : ℝ) : ℂ) • reC zfun - ((2 * (z : ℂ).im : ℝ) : ℂ) • imC zfun

theorem phi_apply (z w : Circle) : phi z w = ((‖(w : ℂ) - z‖ ^ 2 : ℝ) : ℂ) := by
  have hw := Circle.normSq_coe w
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hw hz
  rw [Complex.sq_norm, Complex.normSq_apply]
  apply Complex.ext
  · simp [phi]
    nlinarith
  · simp [phi]

theorem phi_self (z : Circle) : phi z z = 0 := by
  rw [phi_apply]; simp

theorem phi_real (z w : Circle) : (phi z w).im = 0 := by
  rw [phi_apply]; exact Complex.ofReal_im _

/-- The pointwise estimate for the test functions. -/
theorem test_est {T : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ)} (hT : IsPositiveOp T) (x : Circle) :
    |(T (reC zfun) x).re - (x : ℂ).re| ≤ ‖T zfun - zfun‖ ∧
    |(T (imC zfun) x).re - (x : ℂ).im| ≤ ‖T zfun - zfun‖ := by
  have hd : T zfun x = T (reC zfun) x + Complex.I * T (imC zfun) x := by
    conv_lhs => rw [decomp zfun]
    simp
  have hr := real_of_real hT (reC zfun) (fun y => by simp) x
  have hi := real_of_real hT (imC zfun) (fun y => by simp) x
  have hn : ‖T zfun x - zfun x‖ ≤ ‖T zfun - zfun‖ := (T zfun - zfun).norm_coe_le_norm x
  have h1 := Complex.abs_re_le_norm (T zfun x - zfun x)
  have h2 := Complex.abs_im_le_norm (T zfun x - zfun x)
  rw [hd] at h1 h2
  simp only [ContinuousMap.sub_apply, hd, zfun_apply] at hn
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, hr, hi, zfun_apply, ContinuousMap.sub_apply] at h1 h2
  constructor
  · calc _ = |(T (reC zfun) x).re + (0 * (T (imC zfun) x).re - 1 * 0) - (x : ℂ).re| := by ring_nf
      _ ≤ _ := h1.trans hn
  · calc _ = |0 + (0 * 0 + 1 * (T (imC zfun) x).re) - (x : ℂ).im| := by ring_nf
      _ ≤ _ := h2.trans hn

/-- The bound for `T (phi z)` at `z`. -/
theorem phi_est {T : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ)} (hT : IsPositiveOp T) (z : Circle) :
    |(T (phi z) z).re| ≤ 2 * ‖T 1 - 1‖ + 4 * ‖T zfun - zfun‖ := by
  have hexp : (T (phi z) z).re = 2 * ((T 1 z).re - 1)
      - (2 * (z : ℂ).re) * ((T (reC zfun) z).re - (z : ℂ).re)
      - (2 * (z : ℂ).im) * ((T (imC zfun) z).re - (z : ℂ).im) := by
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    simp only [phi, map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    nlinarith
  have ha : |(T 1 z).re - 1| ≤ ‖T 1 - 1‖ := by
    have := Complex.abs_re_le_norm (T 1 z - 1)
    have h2 : ‖T 1 z - 1‖ ≤ ‖T 1 - 1‖ := (T 1 - 1).norm_coe_le_norm z
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  obtain ⟨hb1, hb2⟩ := test_est hT z
  have hre : |(z : ℂ).re| ≤ 1 := by
    have := Complex.abs_re_le_norm (z : ℂ); rwa [Circle.norm_coe] at this
  have him : |(z : ℂ).im| ≤ 1 := by
    have := Complex.abs_im_le_norm (z : ℂ); rwa [Circle.norm_coe] at this
  rw [hexp]
  have e1 : |(2 * (z : ℂ).re) * ((T (reC zfun) z).re - (z : ℂ).re)| ≤ 2 * ‖T zfun - zfun‖ := by
    rw [abs_mul, abs_mul]
    have := abs_nonneg ((T (reC zfun) z).re - (z : ℂ).re)
    simp only [abs_two]
    nlinarith
  have e2 : |(2 * (z : ℂ).im) * ((T (imC zfun) z).re - (z : ℂ).im)| ≤ 2 * ‖T zfun - zfun‖ := by
    rw [abs_mul, abs_mul]
    have := abs_nonneg ((T (imC zfun) z).re - (z : ℂ).im)
    simp only [abs_two]
    nlinarith
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨b1, b2⟩ := abs_le.1 e1
  obtain ⟨c1, c2⟩ := abs_le.1 e2
  rw [abs_le]; constructor <;> linarith

/-- The Korovkin estimate for a real valued function. -/
theorem real_est (g : C(Circle, ℂ)) (hg : ∀ x, (g x).im = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ T : C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ), IsPositiveOp T →
      ‖T g - g‖ ≤ ε * (1 + ‖T 1 - 1‖) + ‖g‖ * ‖T 1 - 1‖
        + K * (2 * ‖T 1 - 1‖ + 4 * ‖T zfun - zfun‖) := by
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  have hK0 : 0 ≤ 2 * ‖g‖ / δ ^ 2 := by positivity
  refine ⟨2 * ‖g‖ / δ ^ 2, hK0, ?_⟩
  intro T hT
  set K := 2 * ‖g‖ / δ ^ 2 with hKdef
  have hpt : ∀ w z : Circle, |(g w).re - (g z).re| ≤ ε + K * ‖(w : ℂ) - z‖ ^ 2 := by
    intro w z
    have hK : 0 ≤ K * ‖(w : ℂ) - z‖ ^ 2 := by positivity
    by_cases h : dist w z < δ
    · have h1 := hU h
      rw [dist_eq_norm] at h1
      have h2 := Complex.abs_re_le_norm (g w - g z)
      rw [Complex.sub_re] at h2
      linarith
    · replace h := not_lt.1 h
      have hd : dist w z = ‖(w : ℂ) - z‖ := by rw [← dist_eq_norm]; rfl
      have h2 : δ ^ 2 ≤ ‖(w : ℂ) - z‖ ^ 2 := by
        rw [← hd]; exact pow_le_pow_left₀ hδ.le h 2
      have h3 : 2 * ‖g‖ ≤ K * ‖(w : ℂ) - z‖ ^ 2 := by
        rw [hKdef, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith [norm_nonneg g]
      have a1 := Complex.abs_re_le_norm (g w)
      have a2 := Complex.abs_re_le_norm (g z)
      have b1 := g.norm_coe_le_norm w
      have b2 := g.norm_coe_le_norm z
      have := abs_sub (g w).re (g z).re
      linarith
  have hB0 : 0 ≤ ε * (1 + ‖T 1 - 1‖) + ‖g‖ * ‖T 1 - 1‖
      + K * (2 * ‖T 1 - 1‖ + 4 * ‖T zfun - zfun‖) := by positivity
  refine (ContinuousMap.norm_le _ hB0).2 (fun z => ?_)
  set c := (g z).re with hc
  set a := ‖T 1 - 1‖
  set b := ‖T zfun - zfun‖
  set r := (T 1 z).re with hr
  set p := (T (phi z) z).re with hp
  have hpe : |p| ≤ 2 * a + 4 * b := phi_est hT z
  have ha : |r - 1| ≤ a := by
    have := Complex.abs_re_le_norm (T 1 z - 1)
    have h2 : ‖T 1 z - 1‖ ≤ ‖T 1 - 1‖ := (T 1 - 1).norm_coe_le_norm z
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have hcg : |c| ≤ ‖g‖ := (Complex.abs_re_le_norm (g z)).trans (g.norm_coe_le_norm z)
  -- upper bound
  have hup : (T g z).re ≤ (c + ε) * r + K * p := by
    have h := re_mono hT g (((c + ε : ℝ) : ℂ) • (1 : C(Circle, ℂ)) + ((K : ℝ) : ℂ) • phi z) hg
      (fun w => by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul,
          phi_real, mul_zero, add_zero])
      (fun w => by
        simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          phi_apply]
        have := (abs_le.1 (hpt w z)).2
        linarith) z
    simpa only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul] using h
  have hlo : (c - ε) * r - K * p ≤ (T g z).re := by
    have h := re_mono hT (((c - ε : ℝ) : ℂ) • (1 : C(Circle, ℂ)) - ((K : ℝ) : ℂ) • phi z) g
      (fun w => by
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one, Complex.sub_im, Complex.ofReal_im, Complex.im_ofReal_mul,
          phi_real, mul_zero, sub_zero]) hg
      (fun w => by
        simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
          smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul,
          phi_apply]
        have := (abs_le.1 (hpt w z)).1
        linarith) z
    simpa only [map_sub, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] using h
  have heq : (T g - g) z = (((T g z).re - c : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hc]
    · simp [real_of_real hT g hg z, hg z]
  rw [heq, Complex.norm_real, Real.norm_eq_abs]
  have hcr : |c * (r - 1)| ≤ ‖g‖ * a := by
    rw [abs_mul]; exact mul_le_mul hcg ha (abs_nonneg _) (norm_nonneg _)
  have hKp : |K * p| ≤ K * (2 * a + 4 * b) := by
    rw [abs_mul, abs_of_nonneg hK0]; exact mul_le_mul_of_nonneg_left hpe hK0
  have hr1 := abs_le.1 ha
  have hεr : ε * r ≤ ε * (1 + a) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  have hεr' : 0 ≤ ε * r + ε * (1 + a) := by
    have : 0 ≤ r + (1 + a) := by linarith [norm_nonneg (T 1 - 1)]
    nlinarith
  obtain ⟨u1, u2⟩ := abs_le.1 hcr
  obtain ⟨v1, v2⟩ := abs_le.1 hKp
  rw [abs_le]
  constructor <;> nlinarith

/-- A real valued function is approximated. -/
theorem real_conv (T : ℕ → (C(Circle, ℂ) →ₗ[ℂ] C(Circle, ℂ))) (hT : ∀ n, IsPositiveOp (T n))
    (ha : Tendsto (fun n => ‖T n 1 - 1‖) atTop (𝓝 0))
    (hb : Tendsto (fun n => ‖T n zfun - zfun‖) atTop (𝓝 0))
    (g : C(Circle, ℂ)) (hg : ∀ x, (g x).im = 0) :
    Tendsto (fun n => ‖T n g - g‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨K, -, hK⟩ := real_est g hg (η / 2) (by positivity)
  have hB : Tendsto (fun n => η / 2 * (1 + ‖T n 1 - 1‖) + ‖g‖ * ‖T n 1 - 1‖
      + K * (2 * ‖T n 1 - 1‖ + 4 * ‖T n zfun - zfun‖)) atTop
      (𝓝 (η / 2 * (1 + 0) + ‖g‖ * 0 + K * (2 * 0 + 4 * 0))) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add ha)).add (tendsto_const_nhds.mul ha)).add
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul ha).add (tendsto_const_nhds.mul hb)))
  have hlt : η / 2 * (1 + 0) + ‖g‖ * 0 + K * (2 * 0 + 4 * 0) < η := by linarith
  filter_upwards [hB.eventually (gt_mem_nhds hlt)] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt (hK (T n) (hT n)) hn

end OMA.P332033

theorem OMA.solution : type_of% @OMA.S_mo_332033.main := by
  intro T hT hlim g
  have ha := hlim 1 (by simp)
  have hb := hlim OMA.S_mo_332033.zfun (by simp)
  have hu := OMA.P332033.real_conv T hT ha hb (OMA.P332033.reC g) (fun x => by simp)
  have hv := OMA.P332033.real_conv T hT ha hb (OMA.P332033.imC g) (fun x => by simp)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (by simpa using hu.add hv)
  have he : T n g - g = (T n (OMA.P332033.reC g) - OMA.P332033.reC g)
      + Complex.I • (T n (OMA.P332033.imC g) - OMA.P332033.imC g) := by
    conv_lhs => rw [OMA.P332033.decomp g]
    rw [map_add, map_smul, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul]
