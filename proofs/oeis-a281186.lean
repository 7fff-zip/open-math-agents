import OMAStatements.S_oeis_a281186

open scoped Topology NNReal ENNReal
open Filter Set PowerSeries

namespace OMA.P_oeis_a281186

open OMA.S_oeis_a281186

/-!
## Disproof of Paul D. Hanna's OEIS A281186 Conjecture

At `t = 8 / 3`, the equation `G(x) = exp(G(x)⁻¹ * ∫ G(x)^(8/3) dx)` with `G(0) = 1`
is equivalent to `(1 + y) * y' = exp((5/3) * y)` for `y = log G`, whose inverse is

  `φ(y) = (24 - (15 * y + 24) * exp(-(5/3) * y)) / 25`.

On `(-1, +∞)`, `φ` is strictly increasing with range `(-r₀, R)` where
`R = 24 / 25 = 0.96` and `r₀ = (9 * exp(5/3) - 24) / 25 ≈ 0.9460 < R`.

1. Its inverse `ψ` gives a real-analytic solution `F(x) = exp(ψ(x))` on `(-r₀, R)`,
   and the Taylor series `G = fps F` solves the exact formal power series equation at `t = 8/3`.
2. If all coefficients of `G` were nonnegative, a Tonelli (Pringsheim) argument using
   `FormalMultilinearSeries.changeOrigin` would force the radius of convergence of `G`
   to be at least `R = 24 / 25`.
3. Then `S(x) = ∑ g_n x^n` would be smooth at `-r₀ ∈ (-R, R)`, forcing
   `(1 + log S(-r₀)) * S'(-r₀) = exp((8/3) * log S(-r₀))` with `log S(-r₀) = -1`,
   i.e., `0 = exp(-8/3) > 0`, contradiction!
-/

/-! ### Part 1: The inverse function `φ`, numerical bounds, and analytic solution `F` -/

private noncomputable def R : ℝ := 24 / 25

private noncomputable def r0 : ℝ := (9 * Real.exp (5 / 3) - 24) / 25

private noncomputable def φ (y : ℝ) : ℝ :=
  (24 - (15 * y + 24) * Real.exp (-(5 / 3) * y)) / 25

private lemma φ_zero : φ 0 = 0 := by
  unfold φ
  norm_num

private lemma φ_neg_one : φ (-1) = -r0 := by
  unfold φ r0
  have h : -(5 / 3 : ℝ) * (-1) = 5 / 3 := by norm_num
  rw [h]
  ring

private lemma hasDerivAt_φ (y : ℝ) :
    HasDerivAt φ ((1 + y) * Real.exp (-(5 / 3) * y)) y := by
  have h1 : HasDerivAt (fun t : ℝ => 15 * t + 24) 15 y := by
    simpa using ((hasDerivAt_id y).const_mul 15).add_const 24
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(5 / 3) * t))
      (Real.exp (-(5 / 3) * y) * (-(5 / 3))) y := by
    simpa using ((hasDerivAt_id y).const_mul (-(5 / 3 : ℝ))).exp
  have h3 : HasDerivAt φ
      (-(15 * Real.exp (-(5 / 3) * y) + (15 * y + 24) * (Real.exp (-(5 / 3) * y) * (-(5 / 3)))) / 25) y :=
    ((h1.mul h2).const_sub 24).div_const 25
  exact h3.congr_deriv (by ring)

private lemma continuous_φ : Continuous φ :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_φ y).continuousAt

private lemma analyticAt_φ (y : ℝ) : AnalyticAt ℝ φ y := by
  unfold φ
  have hlin : AnalyticAt ℝ (fun t : ℝ => 15 * t + 24) y :=
    (analyticAt_const.fun_mul analyticAt_id).fun_add analyticAt_const
  have hexp : AnalyticAt ℝ (fun t : ℝ => Real.exp (-(5 / 3) * t)) y :=
    (analyticAt_const.fun_mul analyticAt_id).rexp
  exact (analyticAt_const.fun_sub (hlin.fun_mul hexp)).fun_div analyticAt_const (by norm_num)

private lemma strictMonoOn_φ : StrictMonoOn φ (Set.Ici (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici (-1))
  · exact continuous_φ.continuousOn
  · intro y hy
    rw [interior_Ici] at hy
    rw [(hasDerivAt_φ y).deriv]
    exact mul_pos (by linarith [Set.mem_Ioi.mp hy]) (Real.exp_pos _)

private lemma tendsto_φ_atTop : Tendsto φ atTop (𝓝 R) := by
  have hmul : Tendsto (fun y : ℝ => (5 / 3 : ℝ) * y) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  have h1 : Tendsto (fun y : ℝ => ((5 / 3 : ℝ) * y) * Real.exp (-((5 / 3 : ℝ) * y)))
      atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hmul).congr fun y => by
      simp [pow_one]
  have h2 : Tendsto (fun y : ℝ => Real.exp (-((5 / 3 : ℝ) * y))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
  have hcomb : Tendsto (fun y : ℝ => (24 - (9 * (((5 / 3 : ℝ) * y) *
      Real.exp (-((5 / 3 : ℝ) * y))) + 24 * Real.exp (-((5 / 3 : ℝ) * y)))) / 25)
      atTop (𝓝 ((24 - (9 * 0 + 24 * 0)) / 25)) :=
    ((tendsto_const_nhds.sub ((h1.const_mul 9).add (h2.const_mul 24))).div_const 25)
  have hEq : (fun y : ℝ => (24 - (9 * (((5 / 3 : ℝ) * y) *
      Real.exp (-((5 / 3 : ℝ) * y))) + 24 * Real.exp (-((5 / 3 : ℝ) * y)))) / 25) = φ := by
    funext y
    unfold φ
    have : -((5 / 3 : ℝ) * y) = -(5 / 3 : ℝ) * y := by ring
    rw [this]
    ring
  rw [hEq] at hcomb
  simpa [R] using hcomb

private lemma exp_five_thirds_bounds :
    (8 : ℝ) / 3 < Real.exp (5 / 3) ∧ Real.exp (5 / 3) < 16 / 3 := by
  have hexp5 : Real.exp (5 / 3 : ℝ) ^ 3 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp1 : Real.exp (1 : ℝ) ^ 5 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have he_lo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_hi : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h5_lo : ((8 : ℝ) / 3) ^ 3 < Real.exp (5 / 3 : ℝ) ^ 3 := by
    rw [hexp5, ← hexp1]
    have : (2 : ℝ) ^ 5 ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) he_lo 5
    linarith [show ((8 : ℝ) / 3) ^ 3 < (2 : ℝ) ^ 5 by norm_num]
  have h5_hi : Real.exp (5 / 3 : ℝ) ^ 3 < ((16 : ℝ) / 3) ^ 3 := by
    rw [hexp5, ← hexp1]
    have : Real.exp 1 ^ 5 < (2.72 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ he_hi (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 5 < ((16 : ℝ) / 3) ^ 3 by norm_num]
  constructor
  · exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num)).mp h5_lo
  · exact (pow_lt_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h5_hi

private lemma r0_pos : 0 < r0 := by
  unfold r0
  linarith [exp_five_thirds_bounds.1]

private lemma r0_lt_R : r0 < R := by
  unfold r0 R
  linarith [exp_five_thirds_bounds.2]

private lemma exists_preimage_φ {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) :
    ∃ y : ℝ, -1 < y ∧ φ y = x := by
  have hlt : ∀ᶠ y in atTop, x < φ y :=
    tendsto_φ_atTop.eventually (eventually_gt_nhds hx.2)
  obtain ⟨M, hM1, hMx⟩ := ((eventually_gt_atTop (-1 : ℝ)).and hlt).exists
  have hcont : ContinuousOn φ (Set.Icc (-1) M) := continuous_φ.continuousOn
  have hmem : x ∈ Set.Icc (φ (-1)) (φ M) := by
    rw [φ_neg_one]
    exact ⟨le_of_lt hx.1, le_of_lt hMx⟩
  obtain ⟨y, hyIcc, hyEq⟩ := intermediate_value_Icc (le_of_lt hM1) hcont hmem
  refine ⟨y, ?_, hyEq⟩
  rcases eq_or_lt_of_le hyIcc.1 with rfl | hgt
  · rw [φ_neg_one] at hyEq
    linarith [hx.1]
  · exact hgt

private noncomputable def ψ (x : ℝ) : ℝ :=
  if h : x ∈ Set.Ioo (-r0) R then (exists_preimage_φ h).choose else 0

private lemma neg_one_lt_ψ {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) : -1 < ψ x := by
  simp only [ψ, dif_pos hx]
  exact (exists_preimage_φ hx).choose_spec.1

private lemma φ_ψ {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) : φ (ψ x) = x := by
  simp only [ψ, dif_pos hx]
  exact (exists_preimage_φ hx).choose_spec.2

private lemma zero_mem_Ioo_r0_R : (0 : ℝ) ∈ Set.Ioo (-r0) R :=
  ⟨by linarith [r0_pos], by unfold R; norm_num⟩

private lemma ψ_zero : ψ 0 = 0 := by
  have h0 := zero_mem_Ioo_r0_R
  apply strictMonoOn_φ.injOn (le_of_lt (neg_one_lt_ψ h0)) (by norm_num : (-1 : ℝ) ≤ 0)
  rw [φ_ψ h0, φ_zero]

private lemma analyticAt_ψ {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) : AnalyticAt ℝ ψ x := by
  set y := ψ x
  have hy : -1 < y := neg_one_lt_ψ hx
  have hφx : φ y = x := φ_ψ hx
  have hφ : AnalyticAt ℝ φ y := analyticAt_φ y
  have hφ' : deriv φ y ≠ 0 := by
    rw [(hasDerivAt_φ y).deriv]
    exact ne_of_gt (mul_pos (by linarith) (Real.exp_pos _))
  let r := hφ.hasStrictDerivAt.localInverse φ (deriv φ y) y hφ'
  have hr_an : AnalyticAt ℝ r x := hφx ▸ hφ.analyticAt_localInverse hφ'
  have hr_val : r x = y := by
    rw [← hφx]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  have hr_right : ∀ᶠ u in 𝓝 x, φ (r u) = u :=
    hφx ▸ hφ.hasStrictDerivAt.eventually_right_inverse hφ'
  have hr_gt : ∀ᶠ u in 𝓝 x, -1 < r u :=
    hr_an.continuousAt.eventually (by rw [hr_val]; exact isOpen_Ioi.mem_nhds hy)
  have hu_mem : ∀ᶠ u in 𝓝 x, u ∈ Set.Ioo (-r0) R :=
    isOpen_Ioo.mem_nhds hx
  have heq : ψ =ᶠ[𝓝 x] r := by
    filter_upwards [hr_right, hr_gt, hu_mem] with u hru hgt hu
    exact strictMonoOn_φ.injOn (le_of_lt (neg_one_lt_ψ hu)) (le_of_lt hgt) (by rw [φ_ψ hu, hru])
  exact hr_an.congr heq.symm

private noncomputable def F (x : ℝ) : ℝ := Real.exp (ψ x)

private lemma F_zero : F 0 = 1 := by
  simp [F, ψ_zero]

private lemma analyticAt_F {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) : AnalyticAt ℝ F x :=
  (analyticAt_ψ hx).rexp

private lemma deriv_ψ_mul {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) :
    ((1 + ψ x) * Real.exp (-(5 / 3) * ψ x)) * deriv ψ x = 1 := by
  have hψ : HasDerivAt ψ (deriv ψ x) x := (analyticAt_ψ hx).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (φ ∘ ψ) (((1 + ψ x) * Real.exp (-(5 / 3) * ψ x)) * deriv ψ x) x :=
    (hasDerivAt_φ (ψ x)).comp x hψ
  have hid : (φ ∘ ψ) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
    exact φ_ψ hu
  have h1 : HasDerivAt (φ ∘ ψ) 1 x := (hasDerivAt_id x).congr_of_eventuallyEq hid
  exact hcomp.unique h1

private lemma F_ode {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) :
    (1 + ψ x) * deriv F x = Real.exp ((8 / 3) * ψ x) := by
  have hψ : HasDerivAt ψ (deriv ψ x) x := (analyticAt_ψ hx).differentiableAt.hasDerivAt
  have hF : HasDerivAt F (Real.exp (ψ x) * deriv ψ x) x := hψ.exp
  rw [hF.deriv]
  have hmul := deriv_ψ_mul hx
  have h1 : ((1 + ψ x) * Real.exp (-(5 / 3) * ψ x)) * deriv ψ x * Real.exp ((8 / 3) * ψ x) =
      Real.exp ((8 / 3) * ψ x) := by
    rw [hmul, one_mul]
  have hexp_eq : Real.exp (-(5 / 3) * ψ x) * Real.exp ((8 / 3) * ψ x) = Real.exp (ψ x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (1 + ψ x) * (Real.exp (ψ x) * deriv ψ x)
        = (1 + ψ x) * (Real.exp (-(5 / 3) * ψ x) * Real.exp ((8 / 3) * ψ x) * deriv ψ x) := by
            rw [hexp_eq]
    _ = ((1 + ψ x) * Real.exp (-(5 / 3) * ψ x)) * deriv ψ x * Real.exp ((8 / 3) * ψ x) := by ring
    _ = Real.exp ((8 / 3) * ψ x) := h1

private lemma deriv_F_mul_ψ {x : ℝ} (hx : x ∈ Set.Ioo (-r0) R) :
    deriv (fun t => F t * ψ t) x = Real.exp ((8 / 3) * ψ x) := by
  have hψ : HasDerivAt ψ (deriv ψ x) x := (analyticAt_ψ hx).differentiableAt.hasDerivAt
  have hF : HasDerivAt F (Real.exp (ψ x) * deriv ψ x) x := hψ.exp
  have hprod : HasDerivAt (fun t => F t * ψ t)
      (Real.exp (ψ x) * deriv ψ x * ψ x + F x * deriv ψ x) x := hF.mul hψ
  rw [hprod.deriv, ← F_ode hx, hF.deriv]
  unfold F
  ring

/-! ### Part 2: Formal Taylor series `fps` and exact solution `G = fps F` -/

private noncomputable def fps (f : ℝ → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => iteratedDeriv n f 0 / (n.factorial : ℝ)

private lemma coeff_fps (f : ℝ → ℝ) (n : ℕ) :
    PowerSeries.coeff n (fps f) = iteratedDeriv n f 0 / (n.factorial : ℝ) :=
  PowerSeries.coeff_mk _ _

private lemma constantCoeff_fps (f : ℝ → ℝ) :
    PowerSeries.constantCoeff (fps f) = f 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fps]
  simp

private lemma fps_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) : fps f = fps g := by
  ext n
  rw [coeff_fps, coeff_fps, h.iteratedDeriv_eq n]

private lemma derivative_fps (f : ℝ → ℝ) :
    PowerSeries.derivative ℝ (fps f) = fps (deriv f) := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_fps, coeff_fps, iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

private lemma fps_add {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    fps (fun x => f x + g x) = fps f + fps g := by
  ext n
  rw [coeff_fps, map_add, coeff_fps, coeff_fps]
  have h : iteratedDeriv n (fun x => f x + g x) 0 =
      iteratedDeriv n f 0 + iteratedDeriv n g 0 :=
    iteratedDeriv_add (x := (0 : ℝ)) (n := n)
      (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)
  rw [h, add_div]

private lemma fps_const_mul (c : ℝ) (f : ℝ → ℝ) :
    fps (fun x => c * f x) = PowerSeries.C c * fps f := by
  ext n
  rw [coeff_fps, PowerSeries.coeff_C_mul, coeff_fps]
  have h : iteratedDeriv n (fun x => c * f x) 0 = c * iteratedDeriv n f 0 := by
    simp [iteratedDeriv_const_mul_field]
  rw [h, mul_div_assoc]

private lemma coeff_fps_mul_aux :
    ∀ n : ℕ, ∀ f g : ℝ → ℝ, AnalyticAt ℝ f 0 → AnalyticAt ℝ g 0 →
      PowerSeries.coeff n (fps (fun x => f x * g x)) = PowerSeries.coeff n (fps f * fps g) := by
  intro n
  induction n with
  | zero =>
    intro f g _ _
    simp [coeff_fps, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_fps]
  | succ n ih =>
    intro f g hf hg
    have hmul_deriv : deriv (fun x => f x * g x) =ᶠ[𝓝 0]
        fun x => deriv f x * g x + f x * deriv g x := by
      filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with x hfx hgx
      exact (hfx.differentiableAt.hasDerivAt.mul hgx.differentiableAt.hasDerivAt).deriv
    have hdf : AnalyticAt ℝ (deriv f) 0 := hf.deriv
    have hdg : AnalyticAt ℝ (deriv g) 0 := hg.deriv
    have hstep1 : PowerSeries.coeff n (PowerSeries.derivative ℝ (fps (fun x => f x * g x))) =
        PowerSeries.coeff n (PowerSeries.derivative ℝ (fps f * fps g)) := by
      rw [derivative_fps, fps_congr hmul_deriv,
        fps_add (hdf.fun_mul hg) (hf.fun_mul hdg),
        map_add, ih _ _ hdf hg, ih _ _ hf hdg]
      rw [Derivation.leibniz, map_add, derivative_fps, derivative_fps]
      ring
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hstep1
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact mul_right_cancel₀ hne hstep1

private lemma fps_mul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    fps (fun x => f x * g x) = fps f * fps g := by
  ext n
  exact coeff_fps_mul_aux n f g hf hg

private lemma hasSubst_of_constantCoeff_zero {u : PowerSeries ℝ}
    (hu : PowerSeries.constantCoeff u = 0) : PowerSeries.HasSubst u :=
  PowerSeries.HasSubst.of_constantCoeff_zero' hu

private lemma powerSeries_mul_inv_cancel {f : PowerSeries ℝ}
    (hf : PowerSeries.constantCoeff f = 1) : f * f⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  rw [hf]
  exact one_ne_zero

private lemma powerSeries_inv_mul_cancel {f : PowerSeries ℝ}
    (hf : PowerSeries.constantCoeff f = 1) : f⁻¹ * f = 1 := by
  rw [mul_comm]
  exact powerSeries_mul_inv_cancel hf

private lemma constantCoeff_subst_of_zero {f u : PowerSeries ℝ}
    (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.constantCoeff (f.subst u) = PowerSeries.constantCoeff f := by
  have hsub : PowerSeries.HasSubst u := hasSubst_of_constantCoeff_zero hu
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_single _ 0]
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · intro d hd
    have h0 : PowerSeries.coeff 0 (u ^ d) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, hu, zero_pow hd]
    rw [h0, smul_zero]

private lemma fps_exp {u : ℝ → ℝ} (hu : AnalyticAt ℝ u 0) (hu0 : u 0 = 0) :
    fps (fun x => Real.exp (u x)) = expOf (fps u) := by
  set E := fps (fun x => Real.exp (u x))
  set E' := expOf (fps u)
  have hu_c : PowerSeries.constantCoeff (fps u) = 0 := by rw [constantCoeff_fps, hu0]
  have hsub : PowerSeries.HasSubst (fps u) := hasSubst_of_constantCoeff_zero hu_c
  have hE_c : PowerSeries.constantCoeff E = 1 := by simp [E, constantCoeff_fps, hu0]
  have hE'_c : PowerSeries.constantCoeff E' = 1 := by
    unfold E' expOf
    rw [constantCoeff_subst_of_zero hu_c, PowerSeries.constantCoeff_exp]
  have hdE : PowerSeries.derivative ℝ E = E * PowerSeries.derivative ℝ (fps u) := by
    have hderiv : deriv (fun x => Real.exp (u x)) =ᶠ[𝓝 0]
        fun x => Real.exp (u x) * deriv u x := by
      filter_upwards [hu.eventually_analyticAt] with x hux
      exact hux.differentiableAt.hasDerivAt.exp.deriv
    have hrexp : AnalyticAt ℝ (fun x => Real.exp (u x)) 0 := hu.rexp
    rw [derivative_fps, fps_congr hderiv, fps_mul hrexp hu.deriv, derivative_fps]
  have hdE' : PowerSeries.derivative ℝ E' = E' * PowerSeries.derivative ℝ (fps u) := by
    unfold E' expOf
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp]
  have hinv : E' * E'⁻¹ = 1 := powerSeries_mul_inv_cancel hE'_c
  have hd_prod : PowerSeries.derivative ℝ (E * E'⁻¹) = 0 := by
    rw [Derivation.leibniz, hdE, PowerSeries.derivative_inv', hdE']
    calc
      E * (-(E'⁻¹ ^ 2) * (E' * PowerSeries.derivative ℝ (fps u))) +
          E'⁻¹ * (E * PowerSeries.derivative ℝ (fps u))
          = -(E * E'⁻¹ * (E'⁻¹ * E') * PowerSeries.derivative ℝ (fps u)) +
            E * E'⁻¹ * PowerSeries.derivative ℝ (fps u) := by ring
      _ = -(E * E'⁻¹ * 1 * PowerSeries.derivative ℝ (fps u)) +
            E * E'⁻¹ * PowerSeries.derivative ℝ (fps u) := by
              rw [mul_comm E'⁻¹ E', hinv]
      _ = 0 := by ring
  have hprod_eq : E * E'⁻¹ = 1 := by
    apply PowerSeries.derivative.ext
    · rw [hd_prod, PowerSeries.derivative_one]
    · rw [map_mul, hE_c, one_mul, map_one]
      have := congrArg PowerSeries.constantCoeff hinv
      rw [map_mul, hE'_c, one_mul, map_one] at this
      exact this
  calc
    E = E * (E'⁻¹ * E') := by rw [powerSeries_inv_mul_cancel hE'_c, mul_one]
    _ = (E * E'⁻¹) * E' := by ring
    _ = E' := by rw [hprod_eq, one_mul]

private lemma fps_log {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hf0 : f 0 = 1) :
    fps (fun x => Real.log (f x)) = PowerSeries.logOf (fps f) := by
  set L := fps (fun x => Real.log (f x))
  set L' := PowerSeries.logOf (fps f)
  have hf_c : PowerSeries.constantCoeff (fps f) = 1 := by rw [constantCoeff_fps, hf0]
  have hfm1_c : PowerSeries.constantCoeff (fps f - 1) = 0 := by
    rw [map_sub, hf_c, map_one, sub_self]
  have hsub : PowerSeries.HasSubst (fps f - 1) := hasSubst_of_constantCoeff_zero hfm1_c
  have hdL : PowerSeries.derivative ℝ L * fps f = PowerSeries.derivative ℝ (fps f) := by
    have hpos : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < f x :=
      hf.continuousAt.eventually (by rw [hf0]; exact isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr zero_lt_one))
    have hlog_an : AnalyticAt ℝ (fun x => Real.log (f x)) 0 :=
      hf.log (by rw [hf0]; exact zero_lt_one)
    have hderiv : (fun x => deriv (fun t => Real.log (f t)) x * f x) =ᶠ[𝓝 0] deriv f := by
      filter_upwards [hf.eventually_analyticAt, hpos] with x hfx hfxpos
      have h1 : HasDerivAt (fun t => Real.log (f t)) (deriv f x / f x) x :=
        hfx.differentiableAt.hasDerivAt.log hfxpos.ne'
      rw [h1.deriv, div_mul_cancel₀ _ hfxpos.ne']
    rw [derivative_fps, ← fps_mul hlog_an.deriv hf, fps_congr hderiv, derivative_fps]
  have hgeom : (PowerSeries.mk fun n => (-1 : ℝ) ^ n) * (1 + PowerSeries.X) = 1 := by
    ext n
    cases n with
    | zero =>
      rw [mul_add, mul_one, map_add, PowerSeries.coeff_mk,
        ← pow_one (PowerSeries.X (R := ℝ)), PowerSeries.coeff_mul_X_pow',
        if_neg (by omega)]
      simp
    | succ n =>
      rw [mul_add, mul_one, map_add, PowerSeries.coeff_mk,
        ← pow_one (PowerSeries.X (R := ℝ)), PowerSeries.coeff_mul_X_pow',
        if_pos (Nat.succ_le_succ (Nat.zero_le n)), Nat.add_sub_cancel,
        PowerSeries.coeff_mk, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), pow_succ]
      ring
  have hgeom_subst : ((PowerSeries.mk fun n => (-1 : ℝ) ^ n).subst (fps f - 1)) * fps f = 1 := by
    have h1 := congrArg (fun p : PowerSeries ℝ => p.subst (fps f - 1)) hgeom
    have hsub1 : (1 : PowerSeries ℝ).subst (fps f - 1) = 1 := by
      rw [← PowerSeries.coe_substAlgHom hsub]
      exact map_one (PowerSeries.substAlgHom hsub)
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub, hsub1,
      PowerSeries.subst_X hsub] at h1
    simpa [add_sub_cancel] using h1
  have hdL' : PowerSeries.derivative ℝ L' * fps f = PowerSeries.derivative ℝ (fps f) := by
    unfold L'
    rw [PowerSeries.logOf_eq, PowerSeries.derivative_subst hsub, PowerSeries.deriv_log]
    have hmk : (PowerSeries.mk fun n => algebraMap ℚ ℝ ((-1 : ℚ) ^ n)) =
        PowerSeries.mk fun n => (-1 : ℝ) ^ n := by
      ext n; simp
    rw [hmk, map_sub, PowerSeries.derivative_one, sub_zero]
    calc
      ((PowerSeries.mk fun n => (-1 : ℝ) ^ n).subst (fps f - 1) *
          PowerSeries.derivative ℝ (fps f)) * fps f
          = (((PowerSeries.mk fun n => (-1 : ℝ) ^ n).subst (fps f - 1)) * fps f) *
            PowerSeries.derivative ℝ (fps f) := by ring
      _ = PowerSeries.derivative ℝ (fps f) := by rw [hgeom_subst, one_mul]
  have hd_eq : PowerSeries.derivative ℝ L = PowerSeries.derivative ℝ L' := by
    calc
      PowerSeries.derivative ℝ L
          = (PowerSeries.derivative ℝ L * fps f) * (fps f)⁻¹ := by
              rw [mul_assoc, powerSeries_mul_inv_cancel hf_c, mul_one]
      _ = (PowerSeries.derivative ℝ L' * fps f) * (fps f)⁻¹ := by rw [hdL, hdL']
      _ = PowerSeries.derivative ℝ L' := by
              rw [mul_assoc, powerSeries_mul_inv_cancel hf_c, mul_one]
  apply PowerSeries.derivative.ext hd_eq
  rw [constantCoeff_fps, hf0, Real.log_one, PowerSeries.constantCoeff_logOf hf_c]

private lemma derivative_formalIntegral (f : PowerSeries ℝ) :
    PowerSeries.derivative ℝ (formalIntegral f) = f := by
  ext n
  rw [PowerSeries.coeff_derivative, formalIntegral, PowerSeries.coeff_mk]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add_one]
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ hne

private lemma constantCoeff_formalIntegral (f : PowerSeries ℝ) :
    PowerSeries.constantCoeff (formalIntegral f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalIntegral, PowerSeries.coeff_mk]
  simp

private lemma fps_F_solves :
    PowerSeries.constantCoeff (fps F) = 1 ∧
      fps F = expOf ((fps F)⁻¹ * formalIntegral (rpowOf (fps F) ((8 : ℝ) / 3))) := by
  have h0 := zero_mem_Ioo_r0_R
  have hF0 : AnalyticAt ℝ F 0 := analyticAt_F h0
  have hψ0 : AnalyticAt ℝ ψ 0 := analyticAt_ψ h0
  have hFc : PowerSeries.constantCoeff (fps F) = 1 := by rw [constantCoeff_fps, F_zero]
  refine ⟨hFc, ?_⟩
  have hlogG : PowerSeries.logOf (fps F) = fps ψ := by
    rw [← fps_log hF0 F_zero]
    congr 1
    funext x
    exact Real.log_exp (ψ x)
  have hrpow : rpowOf (fps F) ((8 : ℝ) / 3) = fps (fun x => Real.exp ((8 / 3) * ψ x)) := by
    unfold rpowOf
    rw [hlogG, ← fps_const_mul, ← fps_exp (analyticAt_const.fun_mul hψ0) (by simp [ψ_zero])]
  have hd_prod : PowerSeries.derivative ℝ (fps F * PowerSeries.logOf (fps F)) =
      rpowOf (fps F) ((8 : ℝ) / 3) := by
    rw [hlogG, ← fps_mul hF0 hψ0, derivative_fps, hrpow]
    apply fps_congr
    filter_upwards [isOpen_Ioo.mem_nhds h0] with x hx
    exact deriv_F_mul_ψ hx
  have hint_eq : fps F * PowerSeries.logOf (fps F) =
      formalIntegral (rpowOf (fps F) ((8 : ℝ) / 3)) := by
    apply PowerSeries.derivative.ext
    · rw [hd_prod, derivative_formalIntegral]
    · rw [map_mul, hlogG, constantCoeff_fps, constantCoeff_fps, ψ_zero, mul_zero,
        constantCoeff_formalIntegral]
  have hlog_eq : PowerSeries.logOf (fps F) =
      (fps F)⁻¹ * formalIntegral (rpowOf (fps F) ((8 : ℝ) / 3)) := by
    rw [← hint_eq, ← mul_assoc, powerSeries_inv_mul_cancel hFc, one_mul]
  rw [← hlog_eq, hlogG, ← fps_exp hψ0 ψ_zero]
  rfl

/-! ### Part 3: Pringsheim / Tonelli radius-of-convergence lower bound -/

private noncomputable def g (n : ℕ) : ℝ := PowerSeries.coeff n (fps F)

private noncomputable def pF : FormalMultilinearSeries ℝ ℝ ℝ :=
  FormalMultilinearSeries.ofScalars ℝ g

private lemma hasFPowerSeriesAt_F_zero : HasFPowerSeriesAt F pF 0 := by
  have h := (analyticAt_F zero_mem_Ioo_r0_R).hasFPowerSeriesAt
  have hp : FormalMultilinearSeries.ofScalars ℝ (fun n => iteratedDeriv n F 0 / (n.factorial : ℝ)) =
      pF := by
    unfold pF
    congr 1
    funext n
    simp [g, coeff_fps]
  exact hp ▸ h

private lemma changeOriginSeries_ofScalars_apply_one (c : ℕ → ℝ) (x0 : ℝ) (k l : ℕ) :
    ((FormalMultilinearSeries.ofScalars ℝ c).changeOriginSeries k l (fun _ => x0)) (fun _ => 1) =
      ((k + l).choose l : ℝ) * c (k + l) * x0 ^ l := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  simp only [FormalMultilinearSeries.changeOriginSeries,
    sum_apply, FormalMultilinearSeries.changeOriginSeriesTerm_apply]
  have hterm : ∀ s : {s : Finset (Fin (k + l)) // s.card = l},
      p (k + l) (s.1.piecewise (fun _ => x0) (fun _ => 1)) = c (k + l) * x0 ^ l := by
    intro ⟨s, hs⟩
    simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.prod_ofFn]
    congr 1
    rw [Finset.prod_piecewise]
    simp [hs]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card {s : Finset (Fin (k + l)) // s.card = l} = (k + l).choose l := by
    rw [Fintype.card_subtype]
    have hset : (Finset.univ.filter fun s : Finset (Fin (k + l)) => s.card = l) =
        (Finset.univ : Finset (Fin (k + l))).powersetCard l := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, nsmul_eq_mul]
  ring

private lemma changeOrigin_ofScalars_apply_one' (c : ℕ → ℝ) (x0 : ℝ) (k : ℕ)
    (hs : Summable fun l =>
      (FormalMultilinearSeries.ofScalars ℝ c).changeOriginSeries k l (fun _ => x0)) :
    ((FormalMultilinearSeries.ofScalars ℝ c).changeOrigin x0 k) (fun _ => 1) =
      ∑' l : ℕ, ((k + l).choose l : ℝ) * c (k + l) * x0 ^ l := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  let ev : (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ) →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)
  have heval : ((p.changeOriginSeries k).sum x0) (fun _ => 1) =
      ∑' l : ℕ, (p.changeOriginSeries k l (fun _ => x0)) (fun _ => 1) :=
    (hs.hasSum.map ev ev.continuous).tsum_eq.symm
  rw [FormalMultilinearSeries.changeOrigin, heval]
  exact tsum_congr fun l => changeOriginSeries_ofScalars_apply_one c x0 k l

private lemma tsum_ofReal_binomial_rearrange (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    {x0 h : ℝ} (hx0 : 0 ≤ x0) (hh : 0 ≤ h) :
    (∑' n : ℕ, ENNReal.ofReal (c n * (x0 + h) ^ n)) =
      ∑' k : ℕ, ∑' l : ℕ, ENNReal.ofReal (((k + l).choose l : ℝ) * c (k + l) * x0 ^ l * h ^ k) := by
  let f2 : ℕ × ℕ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (((p.1 + p.2).choose p.2 : ℝ) * c (p.1 + p.2) * x0 ^ p.2 * h ^ p.1)
  have hRHS : (∑' k : ℕ, ∑' l : ℕ,
      ENNReal.ofReal (((k + l).choose l : ℝ) * c (k + l) * x0 ^ l * h ^ k)) =
      ∑' p : ℕ × ℕ, f2 p := (ENNReal.tsum_prod' (f := f2)).symm
  rw [hRHS, ← ENNReal.tsum_fiberwise f2 (fun p : ℕ × ℕ => p.1 + p.2)]
  refine tsum_congr fun n => ?_
  have h2 : ENNReal.ofReal (c n * (x0 + h) ^ n) =
      ∑ k ∈ Finset.range (n + 1),
        ENNReal.ofReal ((n.choose (n - k) : ℝ) * c n * x0 ^ (n - k) * h ^ k) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity [hc n])]
    congr 1
    rw [add_comm x0 h, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.choose_symm hkn]
    ring
  rw [h2]
  let e : {k : ℕ // k ∈ Finset.range (n + 1)} ≃ ↑((fun p : ℕ × ℕ => p.1 + p.2) ⁻¹' {n}) :=
    { toFun := fun ⟨k, hk⟩ => ⟨(k, n - k), Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
        (Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))⟩
      invFun := fun ⟨⟨k, l⟩, hkl⟩ =>
        ⟨k, Finset.mem_range.mpr (by
          have hkl' : k + l = n := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hkl)
          omega)⟩
      left_inv := fun ⟨k, _⟩ => rfl
      right_inv := fun ⟨⟨k, l⟩, hkl⟩ => by
        have hkl' : k + l = n := Set.mem_singleton_iff.mp (Set.mem_preimage.mp hkl)
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · dsimp; omega }
  rw [← e.tsum_eq, tsum_fintype, ← Finset.sum_coe_sort (Finset.range (n + 1))]
  refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [e, f2, Equiv.coe_fn_mk, Nat.add_sub_of_le hkn]

private lemma radius_ge_R_of_nonneg (hnn : ∀ n : ℕ, 0 ≤ g n) :
    ENNReal.ofReal R ≤ pF.radius := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < pF.radius := hasFPowerSeriesAt_F_zero.radius_pos
  have hne_top : pF.radius ≠ ⊤ := ne_top_of_lt (hlt.trans ENNReal.ofReal_lt_top)
  set ρ : ℝ := pF.radius.toReal
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos hpos.ne' hne_top
  have hρ_eq : ENNReal.ofReal ρ = pF.radius := ENNReal.ofReal_toReal hne_top
  have hρ_lt_R : ρ < R := by
    rw [← hρ_eq] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (by unfold R; norm_num)).mp hlt
  have hρ_mem : ρ ∈ Set.Ioo (-r0) R := ⟨by linarith [r0_pos], hρ_lt_R⟩
  obtain ⟨q, δ_e, hq⟩ := analyticAt_F hρ_mem
  have hδ_pos : 0 < δ_e := hq.r_pos
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ENNReal.ofReal δ < δ_e := by
    by_cases htop : δ_e = ⊤
    · exact ⟨ρ / 2, by linarith, by linarith, htop ▸ ENNReal.ofReal_lt_top⟩
    · set d := min (ρ / 2) (δ_e.toReal / 2)
      have hd_pos : 0 < d := lt_min (by linarith) (by
        have := ENNReal.toReal_pos hδ_pos.ne' htop; linarith)
      refine ⟨d, hd_pos, lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hδ_pos.ne' htop)).mpr
        (lt_of_le_of_lt (min_le_right _ _) (by linarith [ENNReal.toReal_pos hδ_pos.ne' htop]))
  obtain ⟨δ, hδ0, hδρ, hδe⟩ := hex_δ
  have hqδ : HasFPowerSeriesOnBall F q ρ (ENNReal.ofReal δ) :=
    hq.mono (ENNReal.ofReal_pos.mpr hδ0) hδe.le
  set x0 : ℝ := ρ - δ / 4 with hx0_def
  set h : ℝ := δ / 2 with hh_def
  have hx0_pos : 0 < x0 := by linarith [hx0_def]
  have hx0_lt_ρ : x0 < ρ := by linarith [hx0_def]
  have hh_pos : 0 < h := by linarith [hh_def]
  -- Step A: `F` agrees with `pF.sum` on `(-min r0 ρ, ρ)`
  have hp_ball : HasFPowerSeriesOnBall pF.sum pF 0 pF.radius := pF.hasFPowerSeriesOnBall hpos
  have hp_an : AnalyticOnNhd ℝ pF.sum (Set.Ioo (-min r0 ρ) ρ) := by
    intro x hx
    have hball : x ∈ Metric.eball (0 : ℝ) pF.radius := by
      rw [Metric.mem_eball, edist_zero_right, ← hρ_eq, Real.enorm_eq_ofReal_abs]
      have habs : |x| < ρ := abs_lt.mpr ⟨by linarith [min_le_right r0 ρ, hx.1], hx.2⟩
      exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr habs
    exact pF.analyticOnNhd x hball
  have hF_an : AnalyticOnNhd ℝ F (Set.Ioo (-min r0 ρ) ρ) := fun x hx =>
    analyticAt_F ⟨by linarith [min_le_left r0 ρ, hx.1], lt_trans hx.2 hρ_lt_R⟩
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-min r0 ρ) ρ :=
    ⟨by linarith [lt_min r0_pos hρ_pos], hρ_pos⟩
  have hF_eq_pF : Set.EqOn F pF.sum (Set.Ioo (-min r0 ρ) ρ) := by
    apply hF_an.eqOn_of_preconnected_of_eventuallyEq hp_an isPreconnected_Ioo h0_mem
    obtain ⟨ε, hε⟩ := hasFPowerSeriesAt_F_zero
    have hε' : HasFPowerSeriesOnBall pF.sum pF 0 ε :=
      hp_ball.mono hε.r_pos hε.r_le
    filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hε.r_pos)] with x hx
    have h1 := hε.hasSum (by simpa using hx)
    have h2 := hε'.hasSum (by simpa using hx)
    simpa using h1.unique h2
  -- Step B: Change origin of `q` from `ρ` to `x0 = ρ + (-δ/4)`
  have hnorm_shift_le : ‖(-δ / 4 : ℝ)‖₊ ≤ ⟨δ, hδ0.le⟩ := by
    change ‖(-δ / 4 : ℝ)‖ ≤ δ
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hnorm_shift : (‖(-δ / 4 : ℝ)‖₊ : ℝ≥0∞) < ENNReal.ofReal δ := by
    rw [ENNReal.ofReal_eq_coe_nnreal hδ0.le, ENNReal.coe_lt_coe]
    change ‖(-δ / 4 : ℝ)‖ < δ
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hq' : HasFPowerSeriesOnBall F (q.changeOrigin (-δ / 4)) x0
      (ENNReal.ofReal δ - (‖(-δ / 4 : ℝ)‖₊ : ℝ≥0∞)) := by
    have := hqδ.changeOrigin hnorm_shift
    have hx_eq : ρ + (-δ / 4) = x0 := by linarith [hx0_def]
    rwa [hx_eq] at this
  -- Step C: Change origin of `pF` from `0` to `x0`
  have hnorm_x0 : (‖x0‖₊ : ℝ≥0∞) < pF.radius := by
    rw [← hρ_eq, ENNReal.ofReal_eq_coe_nnreal hρ_pos.le, ENNReal.coe_lt_coe]
    change ‖x0‖ < ρ
    rw [Real.norm_eq_abs, abs_of_pos hx0_pos]
    exact hx0_lt_ρ
  have hp' : HasFPowerSeriesOnBall pF.sum (pF.changeOrigin x0) x0
      (pF.radius - (‖x0‖₊ : ℝ≥0∞)) := by
    simpa using hp_ball.changeOrigin hnorm_x0
  have hx0_mem : x0 ∈ Set.Ioo (-min r0 ρ) ρ :=
    ⟨by linarith [lt_min r0_pos hρ_pos], hx0_lt_ρ⟩
  have hEq_at_x0 : F =ᶠ[𝓝 x0] pF.sum := by
    filter_upwards [isOpen_Ioo.mem_nhds hx0_mem] with u hu
    exact hF_eq_pF hu
  have hseries_eq : q.changeOrigin (-δ / 4) = pF.changeOrigin x0 :=
    HasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
      hq'.hasFPowerSeriesAt hp'.hasFPowerSeriesAt hEq_at_x0
  -- Step D: Evaluate at `h = δ / 2`, which lies inside the ball of `hq'`!
  have hh_mem : h ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal δ - (‖(-δ / 4 : ℝ)‖₊ : ℝ≥0∞)) := by
    rw [Metric.mem_eball, edist_zero_right]
    have hsub : ENNReal.ofReal δ - (‖(-δ / 4 : ℝ)‖₊ : ℝ≥0∞) = ENNReal.ofReal (3 * δ / 4) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hδ0.le,
        ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ 3 * δ / 4), ← ENNReal.coe_sub,
        ENNReal.coe_inj]
      have hnn_eq : (⟨δ, hδ0.le⟩ - ‖(-δ / 4 : ℝ)‖₊ : ℝ≥0) = ⟨3 * δ / 4, by linarith⟩ := by
        apply NNReal.eq
        rw [NNReal.coe_sub hnorm_shift_le]
        change δ - ‖(-δ / 4 : ℝ)‖ = 3 * δ / 4
        rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
        ring
      exact hnn_eq
    rw [hsub, Real.enorm_eq_ofReal_abs, abs_of_pos hh_pos]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith [hh_def])
  have hsum_q' : Summable fun k : ℕ => (pF.changeOrigin x0 k) (fun _ => h) := by
    rw [← hseries_eq]
    exact (hq'.hasSum hh_mem).summable
  have hs_change : ∀ k : ℕ, Summable fun l => pF.changeOriginSeries k l (fun _ => x0) := by
    intro k
    have hrad := pF.hasFPowerSeriesOnBall_changeOrigin k hpos
    have hx0_ball : x0 ∈ Metric.eball (0 : ℝ) pF.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      exact hnorm_x0
    exact (hrad.hasSum hx0_ball).summable
  have hterm_eq : ∀ k : ℕ, (pF.changeOrigin x0 k) (fun _ => h) =
      ∑' l : ℕ, ((k + l).choose l : ℝ) * g (k + l) * x0 ^ l * h ^ k := by
    intro k
    have hsmul : (pF.changeOrigin x0 k) (fun _ => h) =
        h ^ k * ((pF.changeOrigin x0 k) (fun _ => 1)) := by
      have : (fun _ : Fin k => h) = fun _ => h • (1 : ℝ) := by funext _; simp
      rw [this, ContinuousMultilinearMap.map_smul_univ]
      simp [Finset.prod_const]
    have h1 := changeOrigin_ofScalars_apply_one' g x0 k (hs_change k)
    rw [hsmul, show (pF.changeOrigin x0 k) (fun _ => 1) =
        ∑' l : ℕ, ((k + l).choose l : ℝ) * g (k + l) * x0 ^ l from h1, ← tsum_mul_left]
    refine tsum_congr fun l => by ring
  have hsum_nn : ∀ k : ℕ, 0 ≤ (pF.changeOrigin x0 k) (fun _ => h) := fun k => by
    rw [hterm_eq k]
    exact tsum_nonneg fun l => by positivity [hnn (k + l)]
  have hfin_outer : (∑' k : ℕ, ENNReal.ofReal ((pF.changeOrigin x0 k) (fun _ => h))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hsum_nn hsum_q']
    exact ENNReal.ofReal_ne_top
  have hinner_summable : ∀ k : ℕ,
      Summable fun l : ℕ => ((k + l).choose l : ℝ) * g (k + l) * x0 ^ l * h ^ k := by
    intro k
    let ev : (ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ) ℝ (fun _ => 1)
    have hs1 : Summable fun l => (pF.changeOriginSeries k l (fun _ => x0)) (fun _ => 1) :=
      (hs_change k).map ev ev.continuous
    have hs2 : Summable fun l => ((k + l).choose l : ℝ) * g (k + l) * x0 ^ l :=
      hs1.congr fun l => changeOriginSeries_ofScalars_apply_one g x0 k l
    exact hs2.mul_right (h ^ k)
  have hdouble :
      (∑' n : ℕ, ENNReal.ofReal (g n * (x0 + h) ^ n)) =
        ∑' k : ℕ, ENNReal.ofReal ((pF.changeOrigin x0 k) (fun _ => h)) := by
    rw [tsum_ofReal_binomial_rearrange g hnn hx0_pos.le hh_pos.le]
    refine tsum_congr fun k => ?_
    rw [hterm_eq k, ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity [hnn (k + l)])
      (hinner_summable k)]
  have hfin_sum : (∑' n : ℕ, ENNReal.ofReal (g n * (x0 + h) ^ n)) ≠ ⊤ := by
    rw [hdouble]
    exact hfin_outer
  have hsummable_x0h : Summable fun n : ℕ => ‖pF n‖ * (x0 + h) ^ n := by
    have hEq_term : ∀ n : ℕ, ‖pF n‖ * (x0 + h) ^ n = g n * (x0 + h) ^ n := fun n => by
      rw [pF, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (hnn n)]
    simp_rw [hEq_term]
    refine summable_of_sum_le (c := (∑' n : ℕ, ENNReal.ofReal (g n * (x0 + h) ^ n)).toReal)
      (fun n => by positivity [hnn n]) (fun s => ?_)
    have hs_le : ∑ n ∈ s, ENNReal.ofReal (g n * (x0 + h) ^ n) ≤
        ∑' n : ℕ, ENNReal.ofReal (g n * (x0 + h) ^ n) :=
      ENNReal.sum_le_tsum s
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => by positivity [hnn n])] at hs_le
    exact (ENNReal.ofReal_le_iff_le_toReal hfin_sum).mp hs_le
  let r_nn : ℝ≥0 := ⟨x0 + h, by linarith⟩
  have hle_rad : (r_nn : ℝ≥0∞) ≤ pF.radius :=
    pF.le_radius_of_summable (r := r_nn) hsummable_x0h
  rw [← hρ_eq, ENNReal.ofReal_eq_coe_nnreal hρ_pos.le, ENNReal.coe_le_coe] at hle_rad
  have : x0 + h ≤ ρ := hle_rad
  linarith [hx0_def, hh_def]

/-! ### Part 4: Boundary contradiction at `-r0 ∈ (-R, R)` -/

private lemma not_all_nonneg_g : ¬ ∀ n : ℕ, 0 ≤ g n := by
  intro hnn
  have hrad : ENNReal.ofReal R ≤ pF.radius := radius_ge_R_of_nonneg hnn
  have hR_pos : (0 : ℝ) < R := by unfold R; norm_num
  have hp_pos : 0 < pF.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hR_pos) hrad
  have hS_ball : HasFPowerSeriesOnBall pF.sum pF 0 (ENNReal.ofReal R) :=
    (pF.hasFPowerSeriesOnBall hp_pos).mono (ENNReal.ofReal_pos.mpr hR_pos) hrad
  set S : ℝ → ℝ := pF.sum
  have hS_an : AnalyticOnNhd ℝ S (Set.Ioo (-R) R) := by
    intro x hx
    have hx_ball : x ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal R) := by
      rw [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (abs_lt.mpr hx)
    exact hS_ball.analyticAt_of_mem hx_ball
  have hIoo_sub : Set.Ioo (-r0) R ⊆ Set.Ioo (-R) R :=
    fun x hx => ⟨by linarith [r0_lt_R, hx.1], hx.2⟩
  have hS_eq_F : Set.EqOn S F (Set.Ioo (-r0) R) := by
    apply (hS_an.mono hIoo_sub).eqOn_of_preconnected_of_eventuallyEq
      (fun x hx => analyticAt_F hx) isPreconnected_Ioo zero_mem_Ioo_r0_R
    obtain ⟨ε, hε⟩ := hasFPowerSeriesAt_F_zero
    have hεS : HasFPowerSeriesOnBall S pF 0 ε :=
      (pF.hasFPowerSeriesOnBall hp_pos).mono hε.r_pos hε.r_le
    filter_upwards [Metric.isOpen_eball.mem_nhds (Metric.mem_eball_self hε.r_pos)] with x hx
    have h1 := hεS.hasSum (by simpa using hx)
    have h2 := hε.hasSum (by simpa using hx)
    simpa using h1.unique h2
  have hnegr0_mem : -r0 ∈ Set.Ioo (-R) R := ⟨by linarith [r0_lt_R], by linarith [r0_pos, r0_lt_R]⟩
  have hS_an_neg : AnalyticAt ℝ S (-r0) := hS_an (-r0) hnegr0_mem
  have hS_cont : ContinuousAt S (-r0) := hS_an_neg.continuousAt
  have hdS_cont : ContinuousAt (deriv S) (-r0) := hS_an_neg.deriv.continuousAt
  have hS_ge_exp : ∀ x ∈ Set.Ioo (-r0) R, Real.exp (-1) ≤ S x := by
    intro x hx
    rw [hS_eq_F hx, F]
    exact Real.exp_le_exp.mpr (le_of_lt (neg_one_lt_ψ hx))
  have hmem_nhdsWithin : Set.Ioo (-r0) R ∈ 𝓝[>] (-r0) :=
    Ioo_mem_nhdsGT (by linarith [r0_pos, r0_lt_R])
  have _ : (𝓝[>] (-r0)).NeBot := nhdsGT_neBot (-r0)
  have hS_gt : Tendsto S (𝓝[>] (-r0)) (𝓝 (S (-r0))) :=
    hS_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hS_neg_ge : Real.exp (-1) ≤ S (-r0) :=
    ge_of_tendsto hS_gt (Filter.eventually_of_mem hmem_nhdsWithin hS_ge_exp)
  have hS_neg_pos : 0 < S (-r0) := lt_of_lt_of_le (Real.exp_pos _) hS_neg_ge
  have hlog_neg_ge : -1 ≤ Real.log (S (-r0)) := by
    have := Real.log_le_log (Real.exp_pos _) hS_neg_ge
    rwa [Real.log_exp] at this
  have hlogS_tendsto : Tendsto (fun x => Real.log (S x)) (𝓝[>] (-r0)) (𝓝 (Real.log (S (-r0)))) :=
    ((Real.continuousAt_log hS_neg_pos.ne').comp hS_cont).tendsto.mono_left nhdsWithin_le_nhds
  have hφlogS_tendsto : Tendsto (fun x => φ (Real.log (S x))) (𝓝[>] (-r0))
      (𝓝 (φ (Real.log (S (-r0))))) :=
    ((hasDerivAt_φ _).continuousAt.tendsto).comp hlogS_tendsto
  have hφlogS_eq_id : (fun x => φ (Real.log (S x))) =ᶠ[𝓝[>] (-r0)] id := by
    filter_upwards [hmem_nhdsWithin] with x hx
    rw [hS_eq_F hx, F, Real.log_exp, φ_ψ hx]
    rfl
  have hφlogS_val : φ (Real.log (S (-r0))) = -r0 :=
    tendsto_nhds_unique hφlogS_tendsto
      ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' hφlogS_eq_id.symm)
  have hlog_neg_eq : Real.log (S (-r0)) = -1 := by
    apply strictMonoOn_φ.injOn (Set.mem_Ici.mpr hlog_neg_ge) (Set.mem_Ici.mpr le_rfl)
    rw [hφlogS_val, φ_neg_one]
  have hode_ev : (fun x => (1 + Real.log (S x)) * deriv S x) =ᶠ[𝓝[>] (-r0)]
      fun x => Real.exp ((8 / 3) * Real.log (S x)) := by
    filter_upwards [hmem_nhdsWithin] with x hx
    have hlogx : Real.log (S x) = ψ x := by rw [hS_eq_F hx, F, Real.log_exp]
    have hd_eq : deriv S x = deriv F x := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      exact hS_eq_F hu
    rw [hlogx, hd_eq]
    exact F_ode hx
  have hLHS : Tendsto (fun x => (1 + Real.log (S x)) * deriv S x) (𝓝[>] (-r0))
      (𝓝 ((1 + Real.log (S (-r0))) * deriv S (-r0))) :=
    (tendsto_const_nhds.add hlogS_tendsto).mul (hdS_cont.tendsto.mono_left nhdsWithin_le_nhds)
  have hRHS : Tendsto (fun x => Real.exp ((8 / 3) * Real.log (S x))) (𝓝[>] (-r0))
      (𝓝 (Real.exp ((8 / 3) * Real.log (S (-r0))))) :=
    (Real.continuous_exp.continuousAt.tendsto).comp (tendsto_const_nhds.mul hlogS_tendsto)
  have hcontra := tendsto_nhds_unique hLHS (hRHS.congr' hode_ev.symm)
  rw [hlog_neg_eq] at hcontra
  have h0 : (0 : ℝ) = Real.exp (-(8 / 3 : ℝ)) := by
    simpa [show (8 / 3 : ℝ) * (-1) = -(8 / 3 : ℝ) by ring] using hcontra
  exact (Real.exp_pos (-(8 / 3 : ℝ))).ne h0

end OMA.P_oeis_a281186

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a281186.main) := by
  intro hmain
  obtain ⟨h0, hEq⟩ := OMA.P_oeis_a281186.fps_F_solves
  have hnn : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (OMA.P_oeis_a281186.fps OMA.P_oeis_a281186.F) :=
    (hmain ((8 : ℝ) / 3) _ h0 hEq).mpr le_rfl
  exact OMA.P_oeis_a281186.not_all_nonneg_g hnn
