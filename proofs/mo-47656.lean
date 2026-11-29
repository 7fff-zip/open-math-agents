import OMAStatements.S_mo_47656

namespace Proof_S_mo_47656

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped Topology unitInterval

private noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

private theorem integrable_poly (p : Polynomial ℝ) : Integrable p.eval γ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.fun_add hq
  | monomial n a =>
    simpa only [eval_monomial] using
      (integrable_pow_of_integrable_exp_mul (t := 1) one_ne_zero
        (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1) (integrable_exp_mul_gaussianReal (-1)) n).const_mul a

/-- Maclaurin polynomials for sine, with the even-order remainder used below. -/
private noncomputable def sinTaylor (d : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d + 1), C ((k.factorial : ℝ)⁻¹ * iteratedDeriv k Real.sin 0) * X ^ k

private theorem sinTaylor_eval (d : ℕ) (x : ℝ) (hx : 0 ≠ x) :
    (sinTaylor d).eval x = taylorWithinEval Real.sin d (uIcc 0 x) 0 x := by
  rw [taylor_within_apply, sinTaylor, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
    Real.contDiff_sin.contDiffAt left_mem_uIcc]
  simp only [eval_mul, eval_C, eval_pow, eval_X, sub_zero, smul_eq_mul]
  ring

private theorem sinTaylor_error (n : ℕ) (x : ℝ) :
    |Real.sin x - (sinTaylor (2*n+1)).eval x| ≤ x^(2*n+2) / ((2*n+2 : ℕ).factorial : ℝ) := by
  by_cases hx : 0 = x
  · subst x
    rw [sinTaylor, eval_finsetSum, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [zero_pow hk]
    · simp
  · obtain ⟨y, _, hy⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (n := 2*n+1) hx (f := Real.sin) Real.contDiff_sin.contDiffOn
    have hpow : 0 ≤ x^(2*n+2) := by
      rw [show 2*n+2 = 2*(n+1) by omega]
      exact (even_two.mul_right _).pow_nonneg _
    rw [sinTaylor_eval _ _ hx, hy, sub_zero, abs_div, abs_mul, abs_of_nonneg hpow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2*n+2 : ℕ).factorial : ℝ))]
    exact div_le_div_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_right (Real.abs_iteratedDeriv_sin_le_one (2*n+2) y) hpow)
      (by positivity)

private noncomputable def sinUnit (t x : ℝ) : I :=
  ⟨(1 + Real.sin (t*x))/2, ⟨by linarith [Real.neg_one_le_sin (t*x)],
    by linarith [Real.sin_le_one (t*x)]⟩⟩

private theorem sinUnit_continuous (t : ℝ) : Continuous (sinUnit t) := by
  apply Continuous.subtype_mk
  fun_prop

private theorem sinUnit_compl (t x : ℝ) :
    (sinUnit (-t) x : ℝ) = 1 - (sinUnit t x : ℝ) := by
  simp only [sinUnit, neg_mul, Real.sin_neg]
  ring

private noncomputable def sinUpper (t : ℝ) (n : ℕ) : Polynomial ℝ :=
  C (1/2) * (1 + (sinTaylor (2*n+1)).comp (C t * X) +
    C (((2*n+2 : ℕ).factorial : ℝ)⁻¹) * (C t * X)^(2*n+2))

private theorem sinUpper_bounds (t x : ℝ) (n : ℕ) :
    (sinUnit t x : ℝ) ≤ (sinUpper t n).eval x ∧
    (sinUpper t n).eval x ≤ (sinUnit t x : ℝ) + |t*x|^(2*n+2) / ((2*n+2 : ℕ).factorial : ℝ) := by
  have h := abs_le.mp (sinTaylor_error n (t*x))
  have hev : Even (2*n+2) := ⟨n+1, by omega⟩
  have habs : |t*x|^(2*n+2) = (t*x)^(2*n+2) := by
    rw [← abs_pow, abs_of_nonneg (hev.pow_nonneg _)]
  rw [habs]
  simp only [sinUpper, eval_mul, eval_C, eval_add, eval_one, eval_comp, eval_X, eval_pow, sinUnit]
  simp only [div_eq_mul_inv] at h ⊢
  constructor <;> linarith [h.1, h.2]

private theorem sinUpper_nonneg (t x : ℝ) (n : ℕ) : 0 ≤ (sinUpper t n).eval x :=
  le_trans (sinUnit t x).property.1 (sinUpper_bounds t x n).1

private theorem sinUpper_le (t x : ℝ) (n : ℕ) :
    (sinUpper t n).eval x ≤ 2 * Real.exp |t*x| := by
  have h := (sinUpper_bounds t x n).2
  linarith [(sinUnit t x).property.2, Real.pow_div_factorial_le_exp |t*x| (abs_nonneg (t*x)) (2*n+2),
    Real.one_le_exp (abs_nonneg (t*x))]

private theorem sinUpper_tendsto (t x : ℝ) :
    Tendsto (fun n ↦ (sinUpper t n).eval x) atTop (𝓝 ((sinUnit t x : ℝ))) := by
  have hm : Tendsto (fun n : ℕ ↦ 2*n+2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by change n ≤ 2*n+2; omega) tendsto_id
  have he := (FloorSemiring.tendsto_pow_div_factorial_atTop |t*x|).comp hm
  have hu := tendsto_const_nhds (x := (sinUnit t x : ℝ)) |>.add he
  rw [add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ (sinUpper_bounds t x n).1) (fun n ↦ (sinUpper_bounds t x n).2)

private noncomputable def bernCoeff (f : C(I, ℝ)) (d : ℕ) (k : Fin (d+1)) : ℝ :=
  (d.choose k : ℝ) * f (bernstein.z k)

/-- Replace each nonnegative Bernstein factor by a polynomial upper bound. -/
private noncomputable def bernUpper (f : C(I, ℝ)) (t : ℝ) (d n : ℕ) : Polynomial ℝ :=
  ∑ k : Fin (d+1), C (bernCoeff f d k) * (sinUpper t n)^k.val *
    (sinUpper (-t) n)^(d-k.val)

private theorem bernUpper_eval (f : C(I, ℝ)) (t x : ℝ) (d n : ℕ) :
    (bernUpper f t d n).eval x = ∑ k : Fin (d+1), bernCoeff f d k *
      ((sinUpper t n).eval x)^k.val * ((sinUpper (-t) n).eval x)^(d-k.val) := by
  simp [bernUpper, eval_finsetSum]

private theorem bernstein_eval (f : C(I, ℝ)) (t x : ℝ) (d : ℕ) :
    bernsteinApproximation d f (sinUnit t x) = ∑ k : Fin (d+1), bernCoeff f d k *
      (sinUnit t x : ℝ)^k.val * (sinUnit (-t) x : ℝ)^(d-k.val) := by
  rw [bernsteinApproximation.apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bernstein_apply, sinUnit_compl]
  simp only [bernCoeff, smul_eq_mul]
  ring

private theorem bernUpper_ge (f : C(I, ℝ)) (hf : ∀ u, 0 ≤ f u)
    (t x : ℝ) (d n : ℕ) :
    bernsteinApproximation d f (sinUnit t x) ≤ (bernUpper f t d n).eval x := by
  rw [bernstein_eval, bernUpper_eval]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hc : 0 ≤ bernCoeff f d k := mul_nonneg (by positivity) (hf _)
  have ht := pow_le_pow_left₀ (sinUnit t x).property.1 (sinUpper_bounds t x n).1 k.val
  have hmt := pow_le_pow_left₀ (sinUnit (-t) x).property.1
    (sinUpper_bounds (-t) x n).1 (d-k.val)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht hc) hmt
    (pow_nonneg (sinUnit (-t) x).property.1 _)
    (mul_nonneg hc (pow_nonneg (sinUpper_nonneg t x n) _))

private theorem bernUpper_integral_tendsto (f : C(I, ℝ)) (hf : ∀ u, 0 ≤ f u)
    (t : ℝ) (d : ℕ) :
    Tendsto (fun n ↦ ∫ x, (bernUpper f t d n).eval x ∂γ) atTop
      (𝓝 (∫ x, bernsteinApproximation d f (sinUnit t x) ∂γ)) := by
  let K : ℝ := ∑ k : Fin (d+1), bernCoeff f d k
  have hc (k : Fin (d+1)) : 0 ≤ bernCoeff f d k := mul_nonneg (by positivity) (hf _)
  refine tendsto_integral_of_dominated_convergence
    (fun x : ℝ ↦ K * (2 * Real.exp |t*x|)^d) (fun n ↦ (integrable_poly _).1) ?_ ?_ ?_
  · have h := integrable_exp_mul_abs
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) ((d : ℝ) * |t|))
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-((d : ℝ) * |t|)))
    have heq (x : ℝ) : K * (2 * Real.exp |t*x|)^d =
        (K * 2^d) * Real.exp (((d : ℝ) * |t|) * |x|) := by
      rw [mul_pow, ← Real.exp_nat_mul, abs_mul, mul_assoc, ← mul_assoc (d : ℝ)]
    simpa only [heq] using h.const_mul (K * 2^d)
  · intro n
    exact ae_of_all _ fun x ↦ by
      rw [bernUpper_eval, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg
          (mul_nonneg (hc k) (pow_nonneg (sinUpper_nonneg t x n) _))
          (pow_nonneg (sinUpper_nonneg (-t) x n) _))]
      unfold K
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have ht := sinUpper_le t x n
      have hmt : (sinUpper (-t) n).eval x ≤ 2 * Real.exp |t*x| := by
        simpa only [neg_mul, abs_neg] using sinUpper_le (-t) x n
      have heq : (2 * Real.exp |t*x|)^d =
          (2 * Real.exp |t*x|)^k.val * (2 * Real.exp |t*x|)^(d-k.val) := by
        rw [← pow_add, Nat.add_sub_of_le k.is_le]
      rw [heq, ← mul_assoc]
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sinUpper_nonneg t x n) ht _) (hc k))
        (pow_le_pow_left₀ (sinUpper_nonneg (-t) x n) hmt _)
        (pow_nonneg (sinUpper_nonneg (-t) x n) _)
        (mul_nonneg (hc k) (pow_nonneg (by positivity) _))
  · exact ae_of_all _ fun x ↦ by
      simp only [bernUpper_eval, bernstein_eval]
      exact tendsto_finsetSum _ fun k _ ↦
        (tendsto_const_nhds.mul ((sinUpper_tendsto t x).pow k.val)).mul
          ((sinUpper_tendsto (-t) x).pow (d-k.val))

private theorem integrable_wrapped (f : C(I, ℝ)) (t : ℝ) :
    Integrable (fun x ↦ f (sinUnit t x)) γ := by
  have h : Continuous (fun x ↦ f (sinUnit t x)) := f.continuous.comp (sinUnit_continuous t)
  exact (integrable_const ‖f‖).mono' h.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm f (sinUnit t x))

private theorem exists_wrapped_majorant (f : C(I, ℝ)) (hf : ∀ u, 0 ≤ f u)
    (t ε : ℝ) (hε : 0 < ε) :
    ∃ p : Polynomial ℝ, (∀ x, f (sinUnit t x) ≤ p.eval x) ∧
      (∫ x, p.eval x ∂γ) ≤ (∫ x, f (sinUnit t x) ∂γ) + ε := by
  let δ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨d, hd⟩ := Metric.tendsto_atTop.mp (bernsteinApproximation_uniform f) δ hδ
  have hdist (x : ℝ) :
      |bernsteinApproximation d f (sinUnit t x) - f (sinUnit t x)| ≤ δ := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (sinUnit t x)).trans (hd d le_rfl).le
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (bernUpper_integral_tendsto f hf t d) δ hδ
  refine ⟨bernUpper f t d n + C δ, ?_, ?_⟩
  · intro x
    rw [eval_add, eval_C]
    linarith [(abs_le.mp (hdist x)).1, bernUpper_ge f hf t x d n]
  · have h₁ := hn n le_rfl
    rw [Real.dist_eq] at h₁
    have h₂ :
        (∫ x, bernsteinApproximation d f (sinUnit t x) ∂γ) ≤
          (∫ x, f (sinUnit t x) + δ ∂γ) := by
      apply integral_mono (integrable_wrapped _ _) ((integrable_wrapped f t).fun_add (integrable_const δ))
      intro x
      linarith [(abs_le.mp (hdist x)).2]
    simp only [eval_add, eval_C]
    rw [integral_add (integrable_poly _) (integrable_const δ)]
    rw [integral_add (integrable_wrapped f t) (integrable_const δ)] at h₂
    simp only [integral_const, Measure.real, IsProbabilityMeasure.measure_univ, ENNReal.toReal_one, one_smul] at h₂ ⊢
    dsimp only [δ] at h₁ h₂ ⊢
    linarith [(abs_lt.mp h₁).2]

private def radius (n : ℕ) : ℝ := (n : ℝ) + 1

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem radius_ge_one (n : ℕ) : 1 ≤ radius n := by
  simp [radius]

private theorem radius_tendsto : Tendsto radius atTop atTop :=
  tendsto_atTop_mono (fun n ↦ by simp [radius]) tendsto_natCast_atTop_atTop

private noncomputable def scale (n : ℕ) : ℝ := (radius n)⁻¹

private theorem scale_pos (n : ℕ) : 0 < scale n := inv_pos.mpr (radius_pos n)

private theorem scale_tendsto : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp radius_tendsto

private noncomputable def ramp (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (1 + radius n * (x-a)))

/-- The ramp is recovered on the interval where arcsine inverts the rescaled sine. -/
private noncomputable def wrappedRamp (a : ℝ) (n : ℕ) : C(I, ℝ) where
  toFun u := ramp a n (radius n * Real.arcsin (2 * (u : ℝ) - 1))
  continuous_toFun := by unfold ramp; fun_prop

private theorem wrappedRamp_bounds (a : ℝ) (n : ℕ) (u : I) :
    0 ≤ wrappedRamp a n u ∧ wrappedRamp a n u ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem scale_abs (n : ℕ) (x : ℝ) : |scale n * x| = |x| / radius n := by
  rw [abs_mul, abs_of_pos (scale_pos n), scale, div_eq_mul_inv, mul_comm]

private theorem wrappedRamp_eq (a x : ℝ) (n : ℕ) (hx : |x| ≤ radius n) :
    wrappedRamp a n (sinUnit (scale n) x) = ramp a n x := by
  have h₁ : |scale n * x| ≤ 1 := by
    rw [scale_abs, div_le_iff₀ (radius_pos n), one_mul]
    exact hx
  have h₂ : Real.arcsin (Real.sin (scale n * x)) = scale n * x :=
    Real.arcsin_sin (by linarith [(abs_le.mp h₁).1, Real.pi_gt_three])
      (by linarith [(abs_le.mp h₁).2, Real.pi_gt_three])
  change ramp a n (radius n * Real.arcsin (2 * ((1 + Real.sin (scale n * x)) / 2) - 1)) =
    ramp a n x
  rw [show 2 * ((1 + Real.sin (scale n * x)) / 2) - 1 = Real.sin (scale n * x) by ring, h₂]
  simp only [scale, ← mul_assoc, mul_inv_cancel₀ (radius_pos n).ne', one_mul]

/-- This term contributes at least one outside the interval where the ramp is recovered. -/
private noncomputable def tailPoly (n : ℕ) : Polynomial ℝ := (C (scale n) * X)^2

private theorem tailPoly_eval (n : ℕ) (x : ℝ) :
    (tailPoly n).eval x = (scale n * x)^2 := by simp [tailPoly]

private theorem tailPoly_ge_one (n : ℕ) (x : ℝ) (hx : radius n < |x|) :
    1 ≤ (tailPoly n).eval x := by
  have h : 1 ≤ |scale n * x| := by
    rw [scale_abs, le_div_iff₀ (radius_pos n), one_mul]
    exact hx.le
  rw [tailPoly_eval, ← sq_abs]
  nlinarith

private theorem tailPoly_le_sq (n : ℕ) (x : ℝ) : (tailPoly n).eval x ≤ x^2 := by
  have h : |scale n * x| ≤ |x| := by
    rw [scale_abs, div_le_iff₀ (radius_pos n)]
    exact le_mul_of_one_le_right (abs_nonneg _) (radius_ge_one n)
  rw [tailPoly_eval, ← sq_abs (scale n * x), ← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem wrapped_majorizes (a x : ℝ) (n : ℕ) :
    OMA.S_mo_47656.halfLineInd a x ≤ wrappedRamp a n (sinUnit (scale n) x) + (tailPoly n).eval x := by
  have h₀ := (wrappedRamp_bounds a n (sinUnit (scale n) x)).1
  rw [OMA.S_mo_47656.halfLineInd]
  by_cases hax : a ≤ x
  · rw [indicator_of_mem (show x ∈ Ici a from hax)]
    by_cases hx : |x| ≤ radius n
    · rw [wrappedRamp_eq a x n hx]
      have h : 1 ≤ 1 + radius n * (x-a) :=
        le_add_of_nonneg_right (mul_nonneg (radius_pos n).le (sub_nonneg.mpr hax))
      simp only [ramp, min_eq_left h, max_eq_right zero_le_one, tailPoly_eval]
      linarith [sq_nonneg (scale n * x)]
    · linarith [tailPoly_ge_one n x (lt_of_not_ge hx)]
  · rw [indicator_of_notMem (show x ∉ Ici a from hax)]
    exact add_nonneg h₀ (by rw [tailPoly_eval]; positivity)

private theorem wrappedRamp_tendsto (a x : ℝ) :
    Tendsto (fun n ↦ wrappedRamp a n (sinUnit (scale n) x)) atTop
      (𝓝 (OMA.S_mo_47656.halfLineInd a x)) := by
  apply tendsto_const_nhds.congr'
  by_cases hax : a ≤ x
  · filter_upwards [radius_tendsto.eventually_ge_atTop |x|] with n hx
    rw [wrappedRamp_eq a x n hx, OMA.S_mo_47656.halfLineInd, indicator_of_mem (show x ∈ Ici a from hax)]
    have h : 1 ≤ 1 + radius n * (x-a) :=
      le_add_of_nonneg_right (mul_nonneg (radius_pos n).le (sub_nonneg.mpr hax))
    simp [ramp, min_eq_left h]
  · filter_upwards [radius_tendsto.eventually_ge_atTop |x|,
      radius_tendsto.eventually_ge_atTop (1 / (a-x))] with n hx hn
    rw [wrappedRamp_eq a x n hx, OMA.S_mo_47656.halfLineInd,
      indicator_of_notMem (show x ∉ Ici a from hax)]
    have h : 1 ≤ radius n * (a-x) := (div_le_iff₀ (sub_pos.mpr (lt_of_not_ge hax))).mp hn
    exact (max_eq_left ((min_le_right _ _).trans (by linarith))).symm

private theorem wrapped_integral_tendsto (a : ℝ) :
    Tendsto (fun n ↦ ∫ x, (wrappedRamp a n (sinUnit (scale n) x) + (tailPoly n).eval x) ∂γ)
      atTop (𝓝 (∫ x, OMA.S_mo_47656.halfLineInd a x ∂γ)) := by
  have hi : Integrable (fun x : ℝ ↦ x^2) γ :=
    (integrable_poly (X^2)).congr (ae_of_all _ fun x ↦ by
      change (X^2 : Polynomial ℝ).eval x = x^2
      rw [eval_pow, eval_X])
  refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ 1 + x^2)
    (fun n ↦ ((integrable_wrapped _ _).fun_add (integrable_poly _)).1)
    ((integrable_const 1).fun_add hi) ?_ ?_
  · intro n
    exact ae_of_all _ fun x ↦ by
      obtain ⟨hl, hu⟩ := wrappedRamp_bounds a n (sinUnit (scale n) x)
      have hp : 0 ≤ (tailPoly n).eval x := by rw [tailPoly_eval]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg hl hp)]
      exact add_le_add hu (tailPoly_le_sq n x)
  · exact ae_of_all _ fun x ↦ by
      have h := ((scale_tendsto.mul_const x).pow 2)
      simpa only [tailPoly_eval, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero]
        using (wrappedRamp_tendsto a x).add h

private theorem exists_majorant_sequence (a : ℝ) :
    ∃ P : ℕ → Polynomial ℝ, (∀ n x, OMA.S_mo_47656.halfLineInd a x ≤ (P n).eval x) ∧
      Tendsto (fun n ↦ ∫ x, (P n).eval x ∂γ) atTop
        (𝓝 (∫ x, OMA.S_mo_47656.halfLineInd a x ∂γ)) := by
  have h (n : ℕ) := exists_wrapped_majorant (wrappedRamp a n)
    (fun u ↦ (wrappedRamp_bounds a n u).1) (scale n) (scale n) (scale_pos n)
  choose p hp hi using h
  refine ⟨fun n ↦ p n + tailPoly n, ?_, ?_⟩
  · intro n x
    rw [eval_add]
    exact (wrapped_majorizes a x n).trans (add_le_add (hp n x) le_rfl)
  · have ht := wrapped_integral_tendsto a
    have hu := ht.add scale_tendsto
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht hu ?_ ?_
    · intro n
      simp only [eval_add]
      exact integral_mono ((integrable_wrapped _ _).fun_add (integrable_poly _))
        ((integrable_poly _).fun_add (integrable_poly _))
        (fun x ↦ add_le_add (hp n x) le_rfl)
    · intro n
      simp only [eval_add]
      rw [integral_add (integrable_poly _) (integrable_poly _),
        integral_add (integrable_wrapped _ _) (integrable_poly _)]
      linarith [hi n]

end Proof_S_mo_47656

theorem OMA.solution : type_of% @OMA.S_mo_47656.main := by
  exact Proof_S_mo_47656.exists_majorant_sequence
