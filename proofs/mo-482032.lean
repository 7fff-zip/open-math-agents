import OMAStatements.S_mo_482032
import Mathlib

namespace OMA.P482032

open Polynomial Filter Topology Set

/-- The complex exponent -1/x^2 + i c/x. -/
noncomputable def ex (c x : ℝ) : ℂ := ((-(x⁻¹) ^ 2 : ℝ) : ℂ) + ((c * x⁻¹ : ℝ) : ℂ) * Complex.I

noncomputable def Ψ (c x : ℝ) : ℂ := if x = 0 then 0 else Complex.exp (ex c x)

noncomputable def K (c : ℝ) (P : ℂ[X]) (x : ℝ) : ℂ := P.eval ((x⁻¹ : ℝ) : ℂ) * Ψ c x

lemma norm_Ψ (c x : ℝ) : ‖Ψ c x‖ = expNegInvGlue (x ^ 2) := by
  unfold Ψ
  by_cases hx : x = 0
  · simp [hx]
  · have : ¬ x ^ 2 ≤ 0 := by
      have : 0 < x ^ 2 := by positivity
      linarith
    simp only [hx, if_false, Complex.norm_exp, expNegInvGlue, this]
    have hre : (ex c x).re = -(x⁻¹) ^ 2 := by
      simp only [ex, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]
      ring
    rw [hre, inv_pow]

lemma poly_bound (P : ℂ[X]) : ∃ S : ℝ, ∀ y : ℝ,
    ‖P.eval (y : ℂ)‖ ≤ S * (1 + y ^ 2) ^ P.natDegree := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖, fun y => ?_⟩
  rw [eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  gcongr
  have hi' : i ≤ P.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : |y| ≤ 1 + y ^ 2 := by
    nlinarith [abs_nonneg y, sq_abs y]
  calc |y| ^ i ≤ (1 + y ^ 2) ^ i := by gcongr
    _ ≤ (1 + y ^ 2) ^ P.natDegree := pow_le_pow_right₀ (by nlinarith) hi'

lemma tendsto_K (c : ℝ) (P : ℂ[X]) : Tendsto (K c P) (𝓝 0) (𝓝 0) := by
  obtain ⟨S, hS⟩ := poly_bound P
  set R : ℝ[X] := Polynomial.C S * (1 + Polynomial.X) ^ P.natDegree
  have hR : Tendsto (fun x : ℝ => R.eval (x ^ 2)⁻¹ * expNegInvGlue (x ^ 2)) (𝓝 0) (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => x ^ 2) (𝓝 0) (𝓝 0) := by
      have := (continuous_pow 2 : Continuous (fun x : ℝ => x ^ 2)).tendsto 0
      simpa using this
    exact (expNegInvGlue.tendsto_polynomial_inv_mul_zero R).comp h2
  refine squeeze_zero_norm (fun x => ?_) hR
  unfold K
  rw [norm_mul, norm_Ψ]
  gcongr
  · exact expNegInvGlue.nonneg _
  · calc _ ≤ S * (1 + (x⁻¹) ^ 2) ^ P.natDegree := hS _
      _ = R.eval (x ^ 2)⁻¹ := by simp [R]

/-- The polynomial giving the derivative of K c P. -/
noncomputable def D (c : ℝ) (P : ℂ[X]) : ℂ[X] :=
  X ^ 2 * (2 * X * P - derivative P - Polynomial.C ((c : ℂ) * Complex.I) * P)

lemma hasDerivAt_K (c : ℝ) (P : ℂ[X]) (x : ℝ) : HasDerivAt (K c P) (K c (D c P) x) x := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hK0 : K c (D c P) 0 = 0 := by simp [K, Ψ]
    rw [hK0, hasDerivAt_iff_tendsto_slope]
    have hK0' : K c P 0 = 0 := by simp [K, Ψ]
    refine ((tendsto_K c (P * X)).mono_left inf_le_left).congr fun y => ?_
    rw [slope_def_module, hK0', sub_zero, sub_zero]
    simp only [K, eval_mul, eval_X, Complex.real_smul]
    push_cast
    ring
  · have hy : HasDerivAt (fun x : ℝ => ((x⁻¹ : ℝ) : ℂ)) ((-(x ^ 2)⁻¹ : ℝ) : ℂ) x :=
      (hasDerivAt_inv hx).ofReal_comp
    have hP := (P.hasDerivAt (((x⁻¹ : ℝ) : ℂ))).comp x hy
    have h1 := ((hasDerivAt_inv hx).pow 2).neg
    have h2 : HasDerivAt (fun x : ℝ => c * x⁻¹) (c * (-(x ^ 2)⁻¹)) x :=
      (hasDerivAt_inv hx).const_mul c
    have hex := h1.ofReal_comp.add (h2.ofReal_comp.mul_const Complex.I)
    have hex' : HasDerivAt (ex c) _ x := hex
    have hE := hex'.cexp
    have hprod := hP.mul hE
    refine (hprod.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [K, Ψ, hx, if_false, D, eval_mul, eval_sub, eval_pow, eval_X, eval_C,
        Function.comp, eval_ofNat]
      push_cast
      ring
    · filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      simp only [mem_compl_iff, mem_singleton_iff] at hy
      simp only [K, Ψ, hy, if_false, Function.comp, Pi.mul_apply]


lemma contDiff_K (c : ℝ) (P : ℂ[X]) {n : ℕ∞} : ContDiff ℝ n (K c P) := by
  apply contDiff_all_iff_nat.2 (fun m => ?_) n
  induction m generalizing P with
  | zero =>
    exact contDiff_zero.2 (Differentiable.continuous fun x => (hasDerivAt_K c P x).differentiableAt)
  | succ m ihm =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨fun x => (hasDerivAt_K c P x).differentiableAt, by simp, ?_⟩
    have : deriv (K c P) = K c (D c P) := funext fun x => (hasDerivAt_K c P x).deriv
    rw [this]
    exact ihm _

/-- The counterexample f(x) = e^(-1/x^2) sin^2(pi/x) + e^(-4/x^2), written in smooth form. -/
noncomputable def F (x : ℝ) : ℝ :=
  (1 / 2) * expNegInvGlue (x ^ 2) - (1 / 2) * (K (2 * Real.pi) 1 x).re +
    expNegInvGlue (x ^ 2 / 4)

lemma F_smooth : ContDiff ℝ (⊤ : ℕ∞) F := by
  unfold F
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => expNegInvGlue (x ^ 2)) :=
    expNegInvGlue.contDiff.comp (contDiff_id.pow 2)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => expNegInvGlue (x ^ 2 / 4)) :=
    expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).div_const 4)
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => (K (2 * Real.pi) 1 x).re) :=
    Complex.reCLM.contDiff.comp (contDiff_K _ _)
  exact ((h1.const_smul (1 / 2 : ℝ)).sub (h3.const_smul (1 / 2 : ℝ))).add h2

lemma F_zero : F 0 = 0 := by simp [F, K, Ψ]

lemma F_eq (x : ℝ) (hx : x ≠ 0) :
    F x = Real.exp (-(x⁻¹) ^ 2) * Real.sin (Real.pi * x⁻¹) ^ 2 + Real.exp (-(4 * (x⁻¹) ^ 2)) := by
  have hx2 : ¬ x ^ 2 ≤ 0 := by
    have : 0 < x ^ 2 := by positivity
    linarith
  have hx3 : ¬ x ^ 2 / 4 ≤ 0 := by
    have : 0 < x ^ 2 / 4 := by positivity
    linarith
  have hre : (K (2 * Real.pi) 1 x).re = Real.exp (-(x⁻¹) ^ 2) * Real.cos (2 * Real.pi * x⁻¹) := by
    simp only [K, Ψ, hx, if_false, eval_one, one_mul, Complex.exp_re, ex, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im]
    ring_nf
  unfold F
  rw [hre]
  simp only [expNegInvGlue, hx2, hx3, if_false]
  have e1 : (x ^ 2)⁻¹ = (x⁻¹) ^ 2 := by rw [inv_pow]
  have e2 : (x ^ 2 / 4)⁻¹ = 4 * (x⁻¹) ^ 2 := by field_simp
  rw [e1, e2]
  have hc : Real.cos (2 * Real.pi * x⁻¹) = 1 - 2 * Real.sin (Real.pi * x⁻¹) ^ 2 := by
    rw [show 2 * Real.pi * x⁻¹ = 2 * (Real.pi * x⁻¹) by ring, Real.cos_two_mul']
    have := Real.sin_sq_add_cos_sq (Real.pi * x⁻¹)
    linarith
  rw [hc]
  ring

lemma F_pos (x : ℝ) (hx : x ≠ 0) : 0 < F x := by
  rw [F_eq x hx]
  have := Real.exp_pos (-(4 * (x⁻¹) ^ 2))
  have : 0 ≤ Real.exp (-(x⁻¹) ^ 2) * Real.sin (Real.pi * x⁻¹) ^ 2 := by positivity
  linarith

lemma F_even (x : ℝ) : F (-x) = F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [F_eq x hx, F_eq (-x) (neg_ne_zero.mpr hx), inv_neg, neg_sq, mul_neg, Real.sin_neg,
      neg_sq]


lemma second_diff (h : ℝ → ℝ) (h1 : Differentiable ℝ h) (h2 : Differentiable ℝ (deriv h))
    (M a d : ℝ) (hd : 0 ≤ d)
    (hM : ∀ x ∈ Icc (a - d) (a + d), |deriv (deriv h) x| ≤ M) :
    |h (a + d) + h (a - d) - 2 * h a| ≤ 2 * M * d ^ 2 := by
  have hder : ∀ s ∈ Icc (0 : ℝ) d, |deriv h (a + s) - deriv h (a - s)| ≤ M * (2 * s) := by
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := deriv h)
      (f' := deriv (deriv h)) (a := a - s) (b := a + s) (C := M)
      (fun x _ => (h2 x).hasDerivAt.hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hM x ⟨by linarith [hx.1, hs.2], by linarith [hx.2, hs.2]⟩)
      (a + s) ⟨by linarith [hs.1], le_rfl⟩
    rw [Real.norm_eq_abs] at this
    calc _ ≤ M * (a + s - (a - s)) := this
      _ = M * (2 * s) := by ring
  have hφ : ∀ s : ℝ, HasDerivAt (fun s => h (a + s) + h (a - s))
      (deriv h (a + s) - deriv h (a - s)) s := by
    intro s
    have e1 := (h1 (a + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add a)
    have e2 := (h1 (a - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub a)
    exact (e1.add e2).congr_deriv (by ring)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a ⟨by linarith, by linarith⟩)
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => h (a + s) + h (a - s))
    (f' := fun s => deriv h (a + s) - deriv h (a - s)) (a := 0) (b := d) (C := M * (2 * d))
    (fun x _ => (hφ x).hasDerivWithinAt)
    (fun x hx => by
      rw [Real.norm_eq_abs]
      calc _ ≤ M * (2 * x) := hder x (Ico_subset_Icc_self hx)
        _ ≤ M * (2 * d) := by gcongr; exact hx.2.le)
    d ⟨hd, le_rfl⟩
  simp only [Real.norm_eq_abs, add_zero, sub_zero] at this
  calc _ = |h (a + d) + h (a - d) - (h a + h a)| := by ring_nf
    _ ≤ M * (2 * d) * d := this
    _ = 2 * M * d ^ 2 := by ring

lemma sin_lower (k : ℕ) (hk : 2 ≤ k) (δ x : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hx : |x - 1 / (k : ℝ)| = δ / (k : ℝ) ^ 2) :
    1 / ((k : ℝ) + 1) ≤ x ∧ δ ≤ |Real.sin (Real.pi * x⁻¹)| := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0 : ℝ) < k := by linarith
  have hd : δ / (k : ℝ) ^ 2 ≤ 1 / (4 * (k : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hab := abs_le.mp hx.le
  have hx1 : 1 / ((k : ℝ) + 1) ≤ x := by
    have : 1 / ((k : ℝ) + 1) ≤ 1 / (k : ℝ) - 1 / (4 * (k : ℝ) ^ 2) := by
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith [hab.1]
  have hx2 : x ≤ 2 / (k : ℝ) := by
    have : 1 / (k : ℝ) + 1 / (4 * (k : ℝ) ^ 2) ≤ 2 / (k : ℝ) := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith [hab.2]
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx1
  refine ⟨hx1, ?_⟩
  set θ := Real.pi * x⁻¹ - (k : ℤ) * Real.pi with hθ
  have hsin : |Real.sin (Real.pi * x⁻¹)| = |Real.sin θ| := by
    rw [hθ, Real.sin_sub_int_mul_pi, abs_mul]
    simp
  -- size of θ
  have hθabs : |θ| = Real.pi * δ / ((k : ℝ) * x) := by
    have e : θ = Real.pi * ((k : ℝ) * (1 / (k : ℝ) - x)) / x := by
      rw [hθ]; push_cast; field_simp
    rw [e, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hkp, abs_of_pos hxpos,
      abs_sub_comm, hx]
    field_simp
  have hkx1 : (1 / 2 : ℝ) ≤ (k : ℝ) * x := by
    have : (k : ℝ) * (1 / ((k : ℝ) + 1)) ≤ (k : ℝ) * x := by gcongr
    have h2 : (1 / 2 : ℝ) ≤ (k : ℝ) * (1 / ((k : ℝ) + 1)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
    linarith
  have hkx2 : (k : ℝ) * x ≤ 2 := by
    have : (k : ℝ) * x ≤ (k : ℝ) * (2 / (k : ℝ)) := by gcongr
    rw [mul_div_cancel₀ _ hkp.ne'] at this
    exact this
  have hlo : Real.pi * δ / 2 ≤ |θ| := by
    rw [hθabs, div_le_div_iff₀ (by norm_num) (by positivity)]
    have := mul_le_mul_of_nonneg_left hkx2 (le_of_lt (mul_pos Real.pi_pos hδ))
    linarith
  have hhi : |θ| ≤ Real.pi / 2 := by
    rw [hθabs, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Real.pi_pos
    nlinarith
  have habs : |Real.sin θ| = Real.sin |θ| := by
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0
        (by linarith [abs_of_nonneg h0 ▸ hhi, Real.pi_pos]))]
    · have hs : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
        (by linarith [abs_of_neg h0 ▸ hhi, Real.pi_pos])
      rw [abs_of_neg h0, Real.sin_neg]
      rw [Real.sin_neg] at hs
      rw [abs_of_nonpos (by linarith)]
  rw [hsin, habs]
  have := Real.mul_le_sin (abs_nonneg θ) hhi
  have hpi := Real.pi_pos
  calc δ = 2 / Real.pi * (Real.pi * δ / 2) := by field_simp
    _ ≤ 2 / Real.pi * |θ| := by gcongr
    _ ≤ _ := this


lemma F_nonneg (x : ℝ) : 0 ≤ F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [F_zero]
  · exact (F_pos x hx).le

lemma sqrtF_at (k : ℕ) (hk : 1 ≤ k) :
    Real.sqrt (F (1 / (k : ℝ))) = Real.exp (-(2 * (k : ℝ) ^ 2)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk0 : (1 / (k : ℝ)) ≠ 0 := by positivity
  rw [F_eq _ hk0]
  have e : (1 / (k : ℝ))⁻¹ = k := by rw [one_div, inv_inv]
  rw [e, show Real.pi * (k : ℝ) = (k : ℝ) * Real.pi by ring, Real.sin_nat_mul_pi]
  have e2 : Real.exp (-(4 * (k : ℝ) ^ 2)) = Real.exp (-(2 * (k : ℝ) ^ 2)) ^ 2 := by
    rw [show Real.exp (-(2 * (k : ℝ) ^ 2)) ^ 2 =
      Real.exp (-(2 * (k : ℝ) ^ 2)) * Real.exp (-(2 * (k : ℝ) ^ 2)) from sq _, ← Real.exp_add]
    ring_nf
  rw [e2]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  exact Real.sqrt_sq (Real.exp_pos _).le

lemma sqrtF_lower (k : ℕ) (hk : 2 ≤ k) (δ x : ℝ) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hx : |x - 1 / (k : ℝ)| = δ / (k : ℝ) ^ 2) :
    δ * Real.exp (-((k : ℝ) + 1) ^ 2 / 2) ≤ Real.sqrt (F x) := by
  obtain ⟨hx1, hs⟩ := sin_lower k hk δ x hδ hδ4 hx
  have hk' : (0 : ℝ) < k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx1
  have hinv : x⁻¹ ≤ (k : ℝ) + 1 := by
    rw [inv_le_comm₀ hxpos (by positivity)]
    rwa [one_div] at hx1
  have hinv0 : 0 < x⁻¹ := inv_pos.mpr hxpos
  rw [Real.le_sqrt' (by positivity), F_eq x hxpos.ne']
  have he : Real.exp (-((k : ℝ) + 1) ^ 2) ≤ Real.exp (-(x⁻¹) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have : (x⁻¹) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := by gcongr
    linarith
  have hs2 : δ ^ 2 ≤ Real.sin (Real.pi * x⁻¹) ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    gcongr
  have e : (δ * Real.exp (-((k : ℝ) + 1) ^ 2 / 2)) ^ 2 = Real.exp (-((k : ℝ) + 1) ^ 2) * δ ^ 2 := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos (-(4 * (x⁻¹) ^ 2))
  have : Real.exp (-((k : ℝ) + 1) ^ 2) * δ ^ 2 ≤
      Real.exp (-(x⁻¹) ^ 2) * Real.sin (Real.pi * x⁻¹) ^ 2 := by
    gcongr
  linarith

theorem disproof_aux : ¬ (∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → f 0 = 0 →
    (∀ x, x ≠ 0 → 0 < f x) → (∀ x, f (-x) = f x) →
      ∃ h : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ x, h x ^ 2 = f x) := by
  intro hmain
  obtain ⟨h, hh, hsq⟩ := hmain F F_smooth F_zero F_pos F_even
  have h1 : Differentiable ℝ h := hh.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv h) := by
    simpa using (hh.iterate_deriv 1).differentiable (by simp)
  have h3 : Continuous (deriv (deriv h)) := by
    simpa using (hh.iterate_deriv 2).continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (h3.continuousOn (s := Icc (0 : ℝ) 1))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by norm_num⟩)
  set g : ℝ → ℝ := fun x => Real.sqrt (F x) with hg
  have hg_cont : Continuous g := F_smooth.continuous.sqrt
  have hsign := isPreconnected_Ioi.eq_or_eq_neg_of_sq_eq (S := Ioi (0 : ℝ))
    h1.continuous.continuousOn hg_cont.continuousOn
    (fun x _ => by simp only [Pi.pow_apply, hg, hsq, Real.sq_sqrt (F_nonneg x)])
    (fun hx => (Real.sqrt_pos.mpr (F_pos _ (ne_of_gt hx))).ne')
  have key : ∀ a d : ℝ, 0 < d → 0 < a - d → a + d ≤ 1 →
      |g (a + d) + g (a - d) - 2 * g a| ≤ 2 * M * d ^ 2 := by
    intro a d hd had hadd
    have hb := second_diff h h1 h2 M a d hd.le (fun x hx => by
      have := hM x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rwa [Real.norm_eq_abs] at this)
    have ha : a ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
    have ha1 : a + d ∈ Ioi (0 : ℝ) := by simp only [mem_Ioi]; linarith
    have ha2 : a - d ∈ Ioi (0 : ℝ) := had
    rcases hsign with hs | hs
    · rw [← hs ha, ← hs ha1, ← hs ha2]; exact hb
    · have e1 := hs ha
      have e2 := hs ha1
      have e3 := hs ha2
      simp only [Pi.neg_apply] at e1 e2 e3
      have : g (a + d) + g (a - d) - 2 * g a = -(h (a + d) + h (a - d) - 2 * h a) := by
        rw [e1, e2, e3]; ring
      rw [this, abs_neg]; exact hb
  -- the choice of k
  set k : ℕ := ⌈M⌉₊ + 5 with hkdef
  have hk5 : (5 : ℝ) ≤ k := by
    have : 5 ≤ k := by omega
    exact_mod_cast this
  have hkM : M + 1 < k := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have : (k : ℝ) = (⌈M⌉₊ : ℝ) + 5 := by rw [hkdef]; push_cast; ring
    linarith
  set kr : ℝ := (k : ℝ) with hkr
  have hkr0 : 0 < kr := by linarith
  set δ := Real.exp (-kr ^ 2) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ4 : δ ≤ 1 / 4 := by
    have h1 := Real.add_one_le_exp (kr ^ 2)
    have h2 : δ * Real.exp (kr ^ 2) = 1 := by rw [hδ, ← Real.exp_add]; simp
    have h3 : (4 : ℝ) ≤ kr ^ 2 + 1 := by nlinarith
    have h4 : (4 : ℝ) ≤ Real.exp (kr ^ 2) := le_trans h3 h1
    nlinarith
  set d := δ / kr ^ 2 with hd
  have hd0 : 0 < d := by positivity
  set a := 1 / kr with ha
  have hk2 : 2 ≤ k := by omega
  have hxp : |(a + d) - 1 / kr| = δ / kr ^ 2 := by
    rw [ha, add_sub_cancel_left, abs_of_pos hd0]
  have hxm : |(a - d) - 1 / kr| = δ / kr ^ 2 := by
    rw [ha, sub_sub_cancel_left, abs_neg, abs_of_pos hd0]
  have lp := sqrtF_lower k hk2 δ (a + d) hδ0 hδ4 hxp
  have lm := sqrtF_lower k hk2 δ (a - d) hδ0 hδ4 hxm
  have ga := sqrtF_at k (by omega)
  have hpos : 0 < a - d := lt_of_lt_of_le (by positivity) (sin_lower k hk2 δ (a - d) hδ0 hδ4 hxm).1
  have hle1 : a + d ≤ 1 := by
    have h1 : d ≤ 1 / kr := by
      rw [hd, div_le_div_iff₀ (by positivity) hkr0]; nlinarith
    have h2 : 1 / kr ≤ 1 / 5 := by
      rw [div_le_div_iff₀ hkr0 (by norm_num)]; linarith
    linarith
  have hkey := key a d hd0 hpos hle1
  have hga : g a = Real.exp (-(2 * kr ^ 2)) := ga
  rw [hga] at hkey
  set y := δ * Real.exp (-(kr + 1) ^ 2 / 2) with hy
  have hgp : y ≤ g (a + d) := lp
  have hgm : y ≤ g (a - d) := lm
  set B := Real.exp (-(2 * kr ^ 2)) with hB
  have hdd : d ^ 2 ≤ B := by
    have : d ^ 2 = δ ^ 2 / kr ^ 4 := by rw [hd]; ring
    rw [this]
    have hδ2 : δ ^ 2 = B := by rw [hδ, hB, sq, ← Real.exp_add]; ring_nf
    rw [hδ2, div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ kr ^ 4 := by
      have : (1 : ℝ) ≤ kr := by linarith
      exact one_le_pow₀ this
    have hB0 : 0 < B := Real.exp_pos _
    nlinarith
  have hcon : y ≤ (M + 1) * B := by
    have := (abs_le.mp hkey).2
    nlinarith
  have hE0 : 0 < Real.exp (2 * kr ^ 2) := Real.exp_pos _
  have hyE : y * Real.exp (2 * kr ^ 2) = Real.exp (kr ^ 2 - (kr + 1) ^ 2 / 2) := by
    rw [hy, hδ, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hBE : B * Real.exp (2 * kr ^ 2) = 1 := by
    rw [hB, ← Real.exp_add]; simp
  have h1 : Real.exp (kr ^ 2 - (kr + 1) ^ 2 / 2) ≤ M + 1 := by
    rw [← hyE]
    calc y * Real.exp (2 * kr ^ 2) ≤ (M + 1) * B * Real.exp (2 * kr ^ 2) := by gcongr
      _ = M + 1 := by rw [mul_assoc, hBE, mul_one]
  have h2 : kr + 1 ≤ Real.exp (kr ^ 2 - (kr + 1) ^ 2 / 2) := by
    calc kr + 1 ≤ Real.exp kr := Real.add_one_le_exp kr
      _ ≤ _ := by apply Real.exp_le_exp.mpr; nlinarith
  linarith

end OMA.P482032

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482032.main) := OMA.P482032.disproof_aux
