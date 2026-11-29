import OMAStatements.S_arxiv_2305_12269

open MeasureTheory Set Metric
open scoped ENNReal NNReal ContDiff

namespace Proof_S_arxiv_2305_12269

/- The finite-scale construction follows the endpoint obstruction in
   Vicente Vergara, arXiv:2610.14201. We use nested bumps and the triangle
   inequality for the second input, which suffices for the choice q = 2. -/

open OMA.S_arxiv_2305_12269

private abbrev E := Space 2
private abbrev P := E × E

private noncomputable def e : E := EuclideanSpace.single 0 1

private lemma norm_e : ‖e‖ = 1 := by
  simp [e]

private def domain : Set P := {w | combinedRadius w ≤ 1}

private lemma measurable_radius : Measurable (combinedRadius (d := 2)) := by
  unfold combinedRadius
  fun_prop

private lemma measurable_domain : MeasurableSet domain :=
  measurableSet_le measurable_radius measurable_const

private lemma radius_norm (w : P) : combinedRadius w = ‖WithLp.toLp 2 w‖ :=
  (WithLp.prod_norm_eq_of_L2 _).symm

private lemma radius_fst (w : P) : ‖w.1‖ ≤ combinedRadius w := by
  rw [radius_norm]
  exact WithLp.norm_fst_le E (WithLp.toLp 2 w)

private lemma radius_snd (w : P) : ‖w.2‖ ≤ combinedRadius w := by
  rw [radius_norm]
  exact WithLp.norm_snd_le E (WithLp.toLp 2 w)

private lemma radius_le (y z : E) : combinedRadius (y,z) ≤ ‖y‖ + ‖z‖ := by
  unfold combinedRadius
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg z)]⟩

private lemma radius_sub (y c z : E) :
    |combinedRadius (y,z) - combinedRadius (c,z)| ≤ ‖y - c‖ := by
  rw [radius_norm, radius_norm]
  calc
    _ ≤ ‖WithLp.toLp 2 (y,z) - WithLp.toLp 2 (c,z)‖ := abs_norm_sub_norm_le _ _
    _ = _ := by rw [← WithLp.toLp_sub, Prod.mk_sub_mk, sub_self, WithLp.norm_toLp_fst]

private lemma domain_pos : 0 < volume domain := by
  apply (measure_ball_pos volume (0 : P) (r := 1/2) (by norm_num)).trans_le
  apply measure_mono
  intro w hw
  have hn : max ‖w.1‖ ‖w.2‖ < 1/2 := by simpa [dist_zero_right, Prod.norm_def] using hw
  exact (radius_le _ _).trans (by
    linarith [le_max_left ‖w.1‖ ‖w.2‖, le_max_right ‖w.1‖ ‖w.2‖])

private lemma domain_finite : volume domain < ⊤ := by
  apply lt_of_le_of_lt (measure_mono _) ((isCompact_closedBall (0 : P) 1).measure_lt_top (μ := volume))
  intro w hw
  have hw' : combinedRadius w ≤ 1 := hw
  simpa [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] using
    max_le (le_trans (radius_fst w) hw') (le_trans (radius_snd w) hw')

private noncomputable def V : ℝ≥0∞ := volume (ball (0 : E) 1)

private lemma V_pos : 0 < V := measure_ball_pos volume _ (by norm_num)

private lemma V_finite : V < ⊤ := measure_ball_lt_top

private lemma volume_ball_sq (x : E) {r : ℝ} (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (r ^ 2) * V := by
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin]
  rfl

private noncomputable def cutoff (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E) :=
  ⟨r, 2*r, hr, by linarith⟩

private noncomputable def scale (k : ℕ) : ℝ := 2 ^ k

private lemma scale_one (k : ℕ) : 1 ≤ scale k := one_le_pow₀ (by norm_num)

private lemma scale_pos (k : ℕ) : 0 < scale k := zero_lt_one.trans_le (scale_one k)

private noncomputable def shell (k : ℕ) : Set E :=
  ball ((scale k / 4) • e) (scale k / 16)

private lemma shell_bounds {k : ℕ} {x : E} (hx : x ∈ shell k) :
    3 * scale k / 16 < ‖x‖ ∧ ‖x‖ < 5 * scale k / 16 := by
  have hd : ‖x - (scale k / 4) • e‖ < scale k / 16 := by
    simpa only [shell, Metric.mem_ball, dist_eq_norm] using hx
  have hc : ‖(scale k / 4) • e‖ = scale k / 4 := by
    simp [norm_smul, norm_e, abs_of_pos (scale_pos k)]
  have hh := (abs_le.mp (abs_norm_sub_norm_le x ((scale k / 4) • e)))
  rw [hc] at hh
  constructor <;> linarith [hh.1, hh.2]

private lemma shell_disjoint : Pairwise (Function.onFun Disjoint shell) := by
  have hsmall : ∀ {i j : ℕ}, i < j → Disjoint (shell i) (shell j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    have hs : 2 * scale i ≤ scale j := by
      have hm : (2 : ℝ) ^ (i + 1) ≤ 2 ^ j :=
        pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
      simpa [scale, pow_succ, mul_comm] using hm
    linarith [(shell_bounds hi).2, (shell_bounds hj).1, scale_pos i]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hsmall h
  · exact (hsmall h).symm

private noncomputable def zBall : Set E := ball ((1 / 4 : ℝ) • e) (1/8)

private lemma z_bounds {z : E} (hz : z ∈ zBall) : 1/8 < ‖z‖ ∧ ‖z‖ < 3/8 := by
  have hd : ‖z - (1 / 4 : ℝ) • e‖ < 1/8 := by
    simpa only [zBall, Metric.mem_ball, dist_eq_norm] using hz
  have hc : ‖(1 / 4 : ℝ) • e‖ = 1/4 := by norm_num [norm_smul, norm_e]
  have hh := abs_le.mp (abs_norm_sub_norm_le z ((1 / 4 : ℝ) • e))
  rw [hc] at hh
  constructor <;> linarith [hh.1, hh.2]

/-- At the center of the first-coordinate section, radial projection sends
    the first coordinate to x / t. -/
private noncomputable def center (t : ℝ) (x z : E) : E :=
  (‖z‖ / Real.sqrt (1 - ‖t⁻¹ • x‖ ^ 2)) • (t⁻¹ • x)

private lemma geometry {t : ℝ} (ht : 1 ≤ t) {x y z : E} (hx : ‖x‖ ≤ t/2)
    (hz : z ∈ zBall) (hy : y ∈ ball (center t x z) (1/(64*t))) :
    (y,z) ∈ domain ∧
    ‖x - (t / combinedRadius (y,z)) • y‖ ≤ 1 ∧
    ‖x - (t / combinedRadius (y,z)) • z‖ ≤ 2*t := by
  have ht0 : 0 < t := by linarith
  let u : E := t⁻¹ • x
  let a : ℝ := Real.sqrt (1 - ‖u‖ ^ 2)
  let s : ℝ := ‖z‖ / a
  let c : E := s • u
  let R : ℝ := combinedRadius (y,z)
  let δ : ℝ := 1/(64*t)
  have hu : ‖u‖ ≤ 1/2 := by
    rw [show ‖u‖ = ‖x‖ / t by
      simp [u, norm_smul, abs_of_pos ht0, div_eq_inv_mul]]
    exact (div_le_iff₀ ht0).mpr (by linarith)
  have ha2 : a ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg u])
  have ha : 1/2 ≤ a := by
    have hn : 0 ≤ a := Real.sqrt_nonneg _
    nlinarith [norm_nonneg u]
  have ha0 : 0 < a := by linarith
  have hz' := z_bounds hz
  have hs0 : 0 ≤ s := div_nonneg (norm_nonneg z) ha0.le
  have hs : s ≤ 2 * ‖z‖ := by
    apply (div_le_iff₀ ha0).mpr
    nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ a - 1/2 by linarith)]
  have hcn : ‖c‖ = s * ‖u‖ := by simp [c, norm_smul, abs_of_nonneg hs0]
  have hcz : ‖c‖ ≤ ‖z‖ := by
    rw [hcn]
    calc
      _ ≤ s * (1/2) := mul_le_mul_of_nonneg_left hu hs0
      _ ≤ _ := by linarith
  have hcR : combinedRadius (c,z) = s := by
    unfold combinedRadius
    rw [Prod.fst, Prod.snd, hcn, Real.sqrt_eq_iff_eq_sq (by positivity) hs0]
    have hzsq : ‖z‖ ^ 2 = s ^ 2 * (1 - ‖u‖ ^ 2) := by
      rw [← ha2, ← mul_pow]
      simp [s, div_mul_cancel₀ _ ha0.ne']
    rw [hzsq]
    ring
  have hδ : δ ≤ 1/64 := by
    apply (div_le_iff₀ (show 0 < 64*t by positivity)).mpr
    linarith
  have hyc : ‖y-c‖ < δ := hy
  have hR : 1/8 < R := hz'.1.trans_le (radius_snd (y,z))
  have hR0 : 0 < R := by linarith
  have hRs : |R - s| ≤ ‖y - c‖ := by
    rw [← hcR]
    exact radius_sub y c z
  have hyn : ‖y‖ ≤ ‖y-c‖ + ‖c‖ := norm_le_norm_sub_add y c
  have hk : (t / R) • (R • u) = x := by
    rw [smul_smul, div_mul_cancel₀ _ hR0.ne']
    simp [u, smul_smul, ht0.ne']
  have hshift : ‖x - (t/R) • y‖ = (t/R) * ‖R • u - y‖ := by
    conv_lhs => rw [← hk, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos ht0 hR0)]
  have hdiff : ‖R • u - y‖ ≤ 2 * δ := by
    calc
      _ ≤ ‖R • u - c‖ + ‖c - y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = |R-s| * ‖u‖ + ‖y-c‖ := by
        rw [show R • u - c = (R-s) • u by rw [sub_smul], norm_smul, Real.norm_eq_abs,
          norm_sub_rev]
      _ ≤ ‖y-c‖ * (1/2) + ‖y-c‖ := by gcongr
      _ ≤ _ := by linarith [norm_nonneg (y-c)]
  refine ⟨(radius_le y z).trans (by linarith [hz'.2]), ?_, ?_⟩
  · rw [hshift, div_mul_eq_mul_div]
    apply (div_le_iff₀ hR0).mpr
    have hh := mul_le_mul_of_nonneg_left hdiff ht0.le
    have hd : t * (2 * δ) = 1/32 := by dsimp [δ]; field_simp; ring
    linarith
  · calc
      _ ≤ ‖x‖ + ‖(t/R) • z‖ := norm_sub_le _ _
      _ = ‖x‖ + (t/R) * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht0 hR0)]
      _ ≤ t/2 + (t/R) * R := by gcongr; exact radius_snd (y,z)
      _ ≤ 2*t := by rw [div_mul_cancel₀ _ hR0.ne']; linarith

private noncomputable def f : E → ℝ := cutoff 1 zero_lt_one

private noncomputable def term (k : ℕ) : E → ℝ :=
  fun x => (scale k)⁻¹ * cutoff (2 * scale k) (by positivity [scale_pos k]) x

private noncomputable def g (N : ℕ) : E → ℝ := ∑ k ∈ Finset.range N, term k

private lemma f_nonneg (x : E) : 0 ≤ f x := ContDiffBump.nonneg _

private lemma f_le (x : E) : f x ≤ 1 := ContDiffBump.le_one _

private lemma term_nonneg (k : ℕ) (x : E) : 0 ≤ term k x :=
  mul_nonneg (inv_nonneg.mpr (scale_pos k).le) (ContDiffBump.nonneg _)

private lemma term_le (k : ℕ) (x : E) : term k x ≤ (scale k)⁻¹ := by
  unfold term
  exact mul_le_of_le_one_right (inv_nonneg.mpr (scale_pos k).le) (ContDiffBump.le_one _)

private lemma g_nonneg (N : ℕ) (x : E) : 0 ≤ g N x := by
  simp only [g, Finset.sum_apply]
  exact Finset.sum_nonneg (fun k _ => term_nonneg k x)

private lemma g_le (N : ℕ) (x : E) : g N x ≤ (N : ℝ) := by
  simp only [g, Finset.sum_apply]
  calc
    _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum (fun k _ =>
      (term_le k x).trans (inv_le_one_of_one_le₀ (scale_one k)))
    _ = _ := by simp

private lemma g_lower {N k : ℕ} (hk : k < N) {x : E} (hx : ‖x‖ ≤ 2 * scale k) :
    (scale k)⁻¹ ≤ g N x := by
  have h1 : cutoff (2 * scale k) (by positivity [scale_pos k]) x = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    simpa [cutoff, Metric.mem_closedBall, dist_zero_right] using hx
  simp only [g, Finset.sum_apply]
  have hs := Finset.single_le_sum (f := fun i => term i x)
    (fun i _ => term_nonneg i x) (Finset.mem_range.mpr hk)
  simpa [term, h1] using hs

private lemma f_smooth : ContDiff ℝ ∞ f := ContDiffBump.contDiff _

private lemma term_smooth (k : ℕ) : ContDiff ℝ ∞ (term k) :=
  contDiff_const.mul (ContDiffBump.contDiff _)

private lemma g_smooth (N : ℕ) : ContDiff ℝ ∞ (g N) := by
  unfold g
  have hfun : (∑ k ∈ Finset.range N, term k) =
      (fun x => ∑ k ∈ Finset.range N, term k x) := by
    funext x
    simp only [Finset.sum_apply]
  rw [hfun]
  exact ContDiff.sum (fun k _ => term_smooth k)

private lemma f_compact : HasCompactSupport f := ContDiffBump.hasCompactSupport _

private lemma term_compact (k : ℕ) : HasCompactSupport (term k) := by
  exact (ContDiffBump.hasCompactSupport _).mul_left

private lemma g_compact (N : ℕ) : HasCompactSupport (g N) := by
  unfold g
  induction Finset.range N using Finset.induction_on with
  | empty => simp [HasCompactSupport, tsupport]
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact (term_compact k).add ih

private noncomputable def asComplex (F : E → ℝ) : E → ℂ := fun x => F x

private lemma complex_smooth {F : E → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (asComplex F) :=
  Complex.ofRealCLM.contDiff.comp hF

private lemma complex_compact {F : E → ℝ} (hF : HasCompactSupport F) :
    HasCompactSupport (asComplex F) :=
  hF.comp_left Complex.ofReal_zero

private lemma complex_norm (F : E → ℝ) (p : ℝ≥0∞) :
    eLpNorm (asComplex F) p volume = eLpNorm F p volume :=
  eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => Complex.norm_real (F x))

private noncomputable def integrand (N : ℕ) (t : ℝ) (x : E) (w : P) : ℝ :=
  f (x - (t / combinedRadius w) • w.1) * g N (x - (t / combinedRadius w) • w.2)

private lemma integrand_nonneg (N : ℕ) (t : ℝ) (x : E) (w : P) :
    0 ≤ integrand N t x w := mul_nonneg (f_nonneg _) (g_nonneg _ _)

private lemma integrand_le (N : ℕ) (t : ℝ) (x : E) (w : P) :
    integrand N t x w ≤ N := by
  unfold integrand
  exact (mul_le_of_le_one_left (g_nonneg _ _) (f_le _)).trans (g_le _ _)

private lemma integrand_measurable (N : ℕ) (t : ℝ) (x : E) :
    Measurable (integrand N t x) := by
  have hf : Measurable f := f_smooth.continuous.measurable
  have hg : Measurable (g N) := (g_smooth N).continuous.measurable
  have hr : Measurable fun w : P => t / combinedRadius w :=
    measurable_const.div measurable_radius
  exact (hf.comp (measurable_const.sub (hr.smul measurable_fst))).mul
    (hg.comp (measurable_const.sub (hr.smul measurable_snd)))

private lemma average_eq (N : ℕ) (t : ℝ) (x : E) :
    ‖bilinearAverage (asComplex f) (asComplex (g N)) t x‖ =
      (volume domain).toReal⁻¹ * ∫ w in domain, integrand N t x w := by
  have hnn : 0 ≤ ∫ w in domain, integrand N t x w :=
    integral_nonneg (integrand_nonneg N t x)
  unfold bilinearAverage
  change ‖(volume domain).toReal⁻¹ •
    ∫ w in domain, (f (x - (t / combinedRadius w) • w.1) : ℂ) *
      (g N (x - (t / combinedRadius w) • w.2) : ℂ)‖ = _
  simp_rw [← Complex.ofReal_mul]
  change ‖(volume domain).toReal⁻¹ • (∫ w in domain, (integrand N t x w : ℂ))‖ = _
  rw [integral_complex_ofReal (f := integrand N t x), norm_smul, Complex.norm_real, Real.norm_of_nonneg
    (inv_nonneg.mpr ENNReal.toReal_nonneg), Real.norm_of_nonneg hnn]

private lemma average_upper (N : ℕ) (t : ℝ) (x : E) :
    ‖bilinearAverage (asComplex f) (asComplex (g N)) t x‖ ≤ N := by
  have : IsFiniteMeasure ((volume : Measure P).restrict domain) :=
    ⟨by simpa using domain_finite⟩
  have hb := norm_integral_le_of_norm_le_const
    (μ := (volume : Measure P).restrict domain)
    (Filter.Eventually.of_forall fun w => (Real.norm_of_nonneg
      (integrand_nonneg N t x w)).trans_le (integrand_le N t x w))
  rw [Real.norm_of_nonneg (integral_nonneg (integrand_nonneg N t x)),
    measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at hb
  have hp := ENNReal.toReal_pos domain_pos.ne' domain_finite.ne
  rw [average_eq]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hp.le)).trans
    (by simp [measureReal_def, mul_comm, hp.ne'])

private lemma average_lintegral (N : ℕ) (t : ℝ) (x : E) :
    ENNReal.ofReal ‖bilinearAverage (asComplex f) (asComplex (g N)) t x‖ =
      (volume domain)⁻¹ * ∫⁻ w in domain, ENNReal.ofReal (integrand N t x w) := by
  have : IsFiniteMeasure ((volume : Measure P).restrict domain) :=
    ⟨by simpa using domain_finite⟩
  have hi : Integrable (integrand N t x) ((volume : Measure P).restrict domain) :=
    (integrable_const (N : ℝ)).mono' (integrand_measurable N t x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => (Real.norm_of_nonneg
        (integrand_nonneg N t x w)).trans_le (integrand_le N t x w))
  rw [average_eq, ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos domain_pos.ne' domain_finite.ne),
    ENNReal.ofReal_toReal domain_finite.ne,
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (integrand_nonneg N t x))]

private lemma constant_lower {X : Type*} [MeasureSpace X] (s : Set X)
    (hs : MeasurableSet s) (b : ℝ≥0∞) (F : X → ℝ≥0∞)
    (h : ∀ x ∈ s, b ≤ F x) :
    b * volume s ≤ ∫⁻ x, F x := by
  classical
  rw [← lintegral_indicator_const hs]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ s
  · simpa [hx] using h x hx
  · simp [hx]

private noncomputable def b : ℝ≥0∞ :=
  (volume domain)⁻¹ * volume zBall * V * ENNReal.ofReal ((1/64 : ℝ)^2)

private lemma b_pos : 0 < b := by
  have hz : 0 < volume zBall := measure_ball_pos volume _ (by norm_num)
  have hd : 0 < (volume domain)⁻¹ := ENNReal.inv_pos.mpr domain_finite.ne
  simp only [b, ENNReal.mul_pos_iff]
  exact ⟨⟨⟨hd, hz⟩, V_pos⟩, by norm_num⟩

private lemma inverse_small_ball {t : ℝ} (ht : 0 < t) (c : E) :
    volume (ball c (1/(64*t))) =
      ENNReal.ofReal ((1/64 : ℝ)^2) * (ENNReal.ofReal t)⁻¹ ^ (2 : ℕ) * V := by
  rw [volume_ball_sq _ (by positivity : 0 < 1/(64*t))]
  rw [show (1 / (64 * t) : ℝ) = (1/64) * t⁻¹ by simp [div_eq_inv_mul, mul_comm],
    mul_pow, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (p := t⁻¹) (by positivity), ENNReal.ofReal_inv_of_pos ht]

/-- Integrating over the sections from the geometry lemma gives a lower
    bound proportional to t⁻³ at each selected scale. -/
private lemma average_lower {N k : ℕ} (hk : k < N) {x : E} (hx : x ∈ shell k) :
    b * (ENNReal.ofReal (scale k))⁻¹ ^ (3 : ℕ) ≤
      ENNReal.ofReal ‖bilinearAverage (asComplex f) (asComplex (g N)) (scale k) x‖ := by
  classical
  let t := scale k
  let T := ENNReal.ofReal t
  let F := domain.indicator (fun w => ENNReal.ofReal (integrand N t x w))
  have hF : Measurable F := (ENNReal.measurable_ofReal.comp
    (integrand_measurable N t x)).indicator measurable_domain
  have hx' : ‖x‖ ≤ t/2 := by
    have h := (shell_bounds hx).2
    have ht := scale_pos k
    dsimp [t]
    linarith
  have hInner (z : E) (hz : z ∈ zBall) :
      T⁻¹ * (ENNReal.ofReal ((1/64 : ℝ)^2) * T⁻¹ ^ (2 : ℕ) * V) ≤
        ∫⁻ y, F (y,z) := by
    rw [← inverse_small_ball (scale_pos k) (center t x z)]
    apply constant_lower _ measurableSet_ball
    intro y hy
    obtain ⟨hD, hY, hZ⟩ := geometry (scale_one k) hx' hz hy
    have hf : f (x - (t / combinedRadius (y,z)) • y) = 1 := by
      apply ContDiffBump.one_of_mem_closedBall
      simpa [cutoff, Metric.mem_closedBall, dist_zero_right] using hY
    have hg := g_lower hk hZ
    have hT : T⁻¹ = ENNReal.ofReal t⁻¹ := (ENNReal.ofReal_inv_of_pos (scale_pos k)).symm
    simpa [F, hD, integrand, hf, hT] using ENNReal.ofReal_le_ofReal hg
  rw [average_lintegral, ← lintegral_indicator measurable_domain, Measure.volume_eq_prod]
  change b * T⁻¹ ^ (3 : ℕ) ≤ (volume domain)⁻¹ * ∫⁻ w, F w ∂volume.prod volume
  rw [lintegral_prod_symm' F hF]
  have hOuter := constant_lower zBall measurableSet_ball _ (fun z => ∫⁻ y, F (y,z)) hInner
  calc
    _ = (volume domain)⁻¹ *
        ((T⁻¹ * (ENNReal.ofReal ((1/64 : ℝ)^2) * T⁻¹ ^ (2 : ℕ) * V)) *
          volume zBall) := by unfold b; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hOuter zero_le

private noncomputable def output (N : ℕ) : E → ℝ :=
  lacunaryMaximal (asComplex f) (asComplex (g N))

private lemma output_lower {N k : ℕ} (hk : k < N) {x : E} (hx : x ∈ shell k) :
    b * (ENNReal.ofReal (scale k))⁻¹ ^ (3 : ℕ) ≤ ‖output N x‖ₑ := by
  have hb : BddAbove (Set.range fun l : ℤ =>
      ‖bilinearAverage (asComplex f) (asComplex (g N)) ((2 : ℝ) ^ (-l)) x‖) :=
    ⟨N, by rintro _ ⟨l, rfl⟩; exact average_upper N _ x⟩
  have hs : ‖bilinearAverage (asComplex f) (asComplex (g N)) (scale k) x‖ ≤ output N x := by
    apply le_csSup hb
    refine ⟨-(k : ℤ), ?_⟩
    simp [scale]
  exact (average_lower hk hx).trans ((ENNReal.ofReal_le_ofReal hs).trans (by
    rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _)))

private lemma lp_formula (F : E → ℝ) {p : ℝ} (hp : 0 < p) :
    eLpNorm F (ENNReal.ofReal p) volume =
      (∫⁻ x, ‖F x‖ₑ ^ p) ^ (1/p) := by
  rw [eLpNorm_eq_eLpNorm' (by simp [hp]) ENNReal.ofReal_ne_top,
    eLpNorm'_eq_lintegral_enorm, ENNReal.toReal_ofReal hp.le]

private lemma cutoff_norm {r : ℝ} (hr : 0 < r) {p : ℝ} (hp : 0 < p) :
    eLpNorm (cutoff r hr : E → ℝ) (ENNReal.ofReal p) volume ≤
      volume (ball (0 : E) (2*r)) ^ (1/p) := by
  classical
  rw [lp_formula _ hp]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  rw [← one_mul (volume (ball (0 : E) (2*r))), ← lintegral_indicator_const measurableSet_ball]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ ball (0 : E) (2*r)
  · rw [Set.indicator_of_mem hx]
    have hn : ‖cutoff r hr x‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (cutoff r hr).nonneg, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (cutoff r hr).le_one
    simpa using ENNReal.rpow_le_rpow hn hp.le
  · have hzero : cutoff r hr x = 0 := by
      apply Function.notMem_support.mp
      rw [ContDiffBump.support_eq]
      exact hx
    simp [hx, hzero, ENNReal.zero_rpow_of_pos hp]

private noncomputable def fBound : ℝ≥0∞ := volume (ball (0 : E) 2)

private noncomputable def gBound : ℝ≥0∞ := 4 * V ^ (1/2 : ℝ)

private lemma f_norm : eLpNorm f 1 volume ≤ fBound := by
  simpa [f, fBound] using cutoff_norm (r := 1) zero_lt_one (p := 1) zero_lt_one

private lemma term_norm (k : ℕ) :
    eLpNorm (term k) (ENNReal.ofReal 2) volume ≤ gBound := by
  let t := scale k
  let T := ENNReal.ofReal t
  have ht : 0 < t := scale_pos k
  have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hTt : T ≠ ⊤ := ENNReal.ofReal_ne_top
  change eLpNorm (t⁻¹ • (cutoff (2*t) (by positivity) : E → ℝ)) (ENNReal.ofReal 2) volume ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs, abs_of_nonneg (inv_nonneg.mpr ht.le),
    ENNReal.ofReal_inv_of_pos ht]
  refine (mul_le_mul_of_nonneg_left (cutoff_norm (r := 2*t) (by positivity) (by norm_num : 0 < (2:ℝ))) zero_le).trans ?_
  rw [volume_ball_sq _ (by positivity), show 2*(2*t) = 4*t by ring,
    mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ht.le]
  change T⁻¹ * (ENNReal.ofReal ((4 : ℝ)^2) * T ^ (2:ℕ) * V) ^ (1/2:ℝ) ≤ gBound
  rw [ENNReal.mul_rpow_of_nonneg _ V (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast T, ← ENNReal.rpow_mul,
    show (↑(2 : ℕ) : ℝ) * (1/2) = 1 by norm_num, ENNReal.rpow_one]
  have hfour : ENNReal.ofReal ((4 : ℝ)^2) ^ (1/2:ℝ) = 4 := by
    rw [ENNReal.ofReal_pow (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hfour, show T⁻¹ * (4 * T * V ^ (1/2:ℝ)) =
    T * T⁻¹ * (4 * V ^ (1/2:ℝ)) by ring, ENNReal.mul_inv_cancel hT0 hTt, one_mul]
  rfl

private lemma g_norm (N : ℕ) : eLpNorm (g N) (ENNReal.ofReal 2) volume ≤ N * gBound := by
  unfold g
  refine (eLpNorm_sum_le (fun k _ => (term_smooth k).continuous.aestronglyMeasurable)
    (by norm_num)).trans ?_
  calc
    _ ≤ ∑ _k ∈ Finset.range N, gBound := Finset.sum_le_sum (fun k _ => term_norm k)
    _ = _ := by simp [nsmul_eq_mul]


private lemma cube_rpow (x : ℝ≥0∞) : (x ^ (3 : ℕ)) ^ (2/3 : ℝ) = x ^ (2 : ℕ) := by
  rw [← ENNReal.rpow_natCast x 3, ← ENNReal.rpow_mul,
    show (↑(3 : ℕ) : ℝ) * (2/3) = ↑(2 : ℕ) by norm_num, ENNReal.rpow_natCast]

private noncomputable def contribution : ℝ≥0∞ :=
  b ^ (2/3 : ℝ) * ENNReal.ofReal ((1/16 : ℝ)^2) * V

private lemma contribution_pos : 0 < contribution :=
  by
    simp only [contribution, ENNReal.mul_pos_iff]
    exact ⟨⟨ENNReal.rpow_pos_of_nonneg b_pos (by norm_num), by norm_num⟩, V_pos⟩

/-- Raising the lower bound to the power 2/3 cancels the scale factor
    from the area of the output ball. -/
private lemma shell_contribution {N k : ℕ} (hk : k < N) :
    contribution ≤ ∫⁻ x in shell k, ‖output N x‖ₑ ^ (2/3 : ℝ) := by
  let t := scale k
  let T := ENNReal.ofReal t
  have ht : 0 < t := scale_pos k
  have hT0 : T ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hTt : T ≠ ⊤ := ENNReal.ofReal_ne_top
  have hs : volume (shell k) = ENNReal.ofReal ((1/16 : ℝ)^2) * T^2 * V := by
    unfold shell
    rw [volume_ball_sq _ (div_pos ht (by norm_num)),
      show scale k / 16 = (1/16) * t by simp [t, div_eq_mul_inv, mul_comm],
      mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow ht.le]
  calc
    contribution = (b * T⁻¹ ^ (3 : ℕ)) ^ (2/3 : ℝ) * volume (shell k) := by
      rw [hs, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), cube_rpow, ← ENNReal.inv_pow]
      unfold contribution
      calc
        _ = (b ^ (2/3 : ℝ) * ENNReal.ofReal ((1/16 : ℝ)^2) * V) * 1 := (mul_one _).symm
        _ = (b ^ (2/3 : ℝ) * ENNReal.ofReal ((1/16 : ℝ)^2) * V) *
            (T^2 * (T^2)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (pow_ne_zero _ hT0) (ENNReal.pow_ne_top hTt)]
        _ = _ := by ring
    _ = ∫⁻ _x in shell k, (b * T⁻¹ ^ (3 : ℕ)) ^ (2/3 : ℝ) := by simp
    _ ≤ _ := setLIntegral_mono' measurableSet_ball (fun _ hx =>
      ENNReal.rpow_le_rpow (output_lower hk hx) (by norm_num))

private lemma output_integral_lower (N : ℕ) :
    (N : ℝ≥0∞) * contribution ≤ ∫⁻ x, ‖output N x‖ₑ ^ (2/3 : ℝ) := by
  classical
  let D : Fin N → Set E := fun k => shell k
  have hmeas : ∀ k, MeasurableSet (D k) := fun _ => measurableSet_ball
  have hdis : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    exact shell_disjoint (fun h => hij (Fin.ext h))
  calc
    _ = ∑ _k : Fin N, contribution := by simp [nsmul_eq_mul]
    _ ≤ ∑ k : Fin N, ∫⁻ x in D k, ‖output N x‖ₑ ^ (2/3 : ℝ) :=
      Finset.sum_le_sum (fun k _ => shell_contribution k.isLt)
    _ = ∫⁻ x in ⋃ k, D k, ‖output N x‖ₑ ^ (2/3 : ℝ) := by
      rw [lintegral_iUnion hmeas hdis, tsum_fintype]
    _ ≤ _ := by
      simpa only [Measure.restrict_univ] using
        (lintegral_mono_set (μ := (volume : Measure E))
          (f := fun x => ‖output N x‖ₑ ^ (2/3 : ℝ)) (subset_univ (⋃ k, D k)))

private lemma output_norm_pow (N : ℕ) :
    (eLpNorm (output N) (ENNReal.ofReal (2/3)) volume) ^ (2/3 : ℝ) =
      ∫⁻ x, ‖output N x‖ₑ ^ (2/3 : ℝ) := by
  rw [lp_formula _ (by norm_num), ← ENNReal.rpow_mul,
    show (1 / (2/3 : ℝ)) * (2/3) = 1 by norm_num, ENNReal.rpow_one]

private lemma contradiction_from_bound (C : ℝ)
    (h : ∀ N : ℕ, eLpNorm (output N) (ENNReal.ofReal (2/3)) volume ≤
      ENNReal.ofReal C * eLpNorm (asComplex f) 1 volume *
        eLpNorm (asComplex (g N)) (ENNReal.ofReal 2) volume) : False := by
  let D := ENNReal.ofReal C * fBound * gBound
  have hD : D ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)
    (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) V_finite.ne).ne)
  have bound (N : ℕ) : eLpNorm (output N) (ENNReal.ofReal (2/3)) volume ≤ D * N := by
    refine (h N).trans ?_
    simp only [complex_norm]
    calc
      _ ≤ ENNReal.ofReal C * fBound * ((N : ℝ≥0∞) * gBound) :=
        by gcongr; exacts [f_norm, g_norm N]
      _ = _ := by unfold D; ring
  have power_bound (N : ℕ) :
      (N : ℝ≥0∞) * contribution ≤ D ^ (2/3 : ℝ) * (N : ℝ≥0∞) ^ (2/3 : ℝ) := by
    have hp := ENNReal.rpow_le_rpow (bound N) (by norm_num : 0 ≤ (2/3 : ℝ))
    rw [output_norm_pow, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hp
    exact (output_integral_lower N).trans hp
  obtain ⟨m, hm0, hm⟩ := ENNReal.exists_nat_pos_mul_gt contribution_pos.ne'
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : 0 ≤ (2/3 : ℝ)) hD).ne
  have hpow := power_bound (m ^ 3)
  rw [Nat.cast_pow, cube_rpow] at hpow
  have hlt := ENNReal.mul_lt_mul_right (a := (m : ℝ≥0∞) ^ (2 : ℕ))
    (pow_ne_zero _ (Nat.cast_pos.mpr hm0).ne') (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)) hm
  exact hpow.not_gt (by
    calc
      _ = (m : ℝ≥0∞)^2 * D ^ (2/3 : ℝ) := mul_comm _ _
      _ < (m : ℝ≥0∞)^2 * ((m : ℝ≥0∞) * contribution) := hlt
      _ = _ := by ring)

end Proof_S_arxiv_2305_12269

open Proof_S_arxiv_2305_12269 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2305_12269.main) := by
  intro h
  obtain ⟨C, _, hC⟩ := h 2 (by norm_num) 2 (by norm_num)
  apply contradiction_from_bound C
  intro N
  have hh := hC (asComplex f) (asComplex (g N))
    (complex_smooth f_smooth) (complex_smooth (g_smooth N))
    (complex_compact f_compact) (complex_compact (g_compact N))
  norm_num at hh ⊢
  exact hh
