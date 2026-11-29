import OMAReductions.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R2
import Mathlib

/-!
# Rational Polynomial C¹ Approximation of Smooth Jordan Curves (`InscribedSquare.R2.H1`)

Given a smooth embedding `γ : Circle → ℝ²`, we construct a sequence of bivariate rational
polynomial pairs `P n : Fin 2 → MvPolynomial (Fin 2) ℚ` whose restrictions `f n` to `Circle`
converge uniformly to `γ`, whose velocities `deriv (f n ∘ Circle.exp)` converge uniformly to
`deriv (γ ∘ Circle.exp)`, and each of which satisfies a positive bi-Lipschitz chord bound.

Proof outline:
1. Smoothness and nowhere-zero velocity of `γ ∘ Circle.exp` from `IsSmoothEmbedding` and
   `contMDiff_circleExp`.
2. Chebyshev-type recursion `cosPoly, sinPoly : ℕ → MvPolynomial (Fin 2) ℚ` evaluating to
   `cos (k * t)` and `sin (k * t)` on `Circle`.
3. Stone–Weierstrass on `AddCircle (2 * π)` (`span_fourier_closure_eq_top`) applied to each
   coordinate derivative `g'`, dropping the tiny constant term via `∫₀^{2π} g' = 0`,
   integrating term-by-term, and rounding real coefficients to `ℚ`.
4. Combining the mean-value slope bound on short arcs with compactness of separated pairs on
   `Circle × Circle` yields a uniform positive chord bound for all sufficiently large `n`.
-/

namespace InscribedSquareR2H1

open Filter Topology Metric Set ContDiff Manifold MeasureTheory Real
open scoped EuclideanGeometry BigOperators

/- ### Part 1: Chebyshev polynomials for `cos (k * t)` and `sin (k * t)` -/

private noncomputable def cosPoly : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => 1
  | k + 1 => MvPolynomial.X 0 * cosPoly k - MvPolynomial.X 1 * sinPoly k
where
  sinPoly : ℕ → MvPolynomial (Fin 2) ℚ
  | 0 => 0
  | k + 1 => MvPolynomial.X 1 * cosPoly k + MvPolynomial.X 0 * sinPoly k

private noncomputable def evalCircle (p : MvPolynomial (Fin 2) ℚ) (z : Circle) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![(z : ℂ).re, (z : ℂ).im] p

private lemma evalCircle_exp_cos_sin (k : ℕ) (t : ℝ) :
    evalCircle (cosPoly k) (Circle.exp t) = Real.cos (k * t) ∧
    evalCircle (cosPoly.sinPoly k) (Circle.exp t) = Real.sin (k * t) := by
  induction k with
  | zero =>
    simp [cosPoly, cosPoly.sinPoly, evalCircle]
  | succ k ih =>
    have hre : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
      rw [Circle.coe_exp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
      rw [Circle.coe_exp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    constructor
    · simp only [cosPoly, evalCircle, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h1 : MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          ![((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im] (cosPoly k) = Real.cos (k * t) := ih.1
      have h2 : MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          ![((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im] (cosPoly.sinPoly k) = Real.sin (k * t) := ih.2
      rw [h1, h2, hre, him]
      push_cast
      rw [add_mul, one_mul, Real.cos_add]
      ring
    · simp only [cosPoly.sinPoly, evalCircle, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul,
        MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have h1 : MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          ![((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im] (cosPoly k) = Real.cos (k * t) := ih.1
      have h2 : MvPolynomial.eval₂ (algebraMap ℚ ℝ)
          ![((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im] (cosPoly.sinPoly k) = Real.sin (k * t) := ih.2
      rw [h1, h2, hre, him]
      push_cast
      rw [add_mul, one_mul, Real.sin_add]
      ring

private lemma evalCircle_cos (k : ℕ) (t : ℝ) :
    evalCircle (cosPoly k) (Circle.exp t) = Real.cos (k * t) :=
  (evalCircle_exp_cos_sin k t).1

private lemma evalCircle_sin (k : ℕ) (t : ℝ) :
    evalCircle (cosPoly.sinPoly k) (Circle.exp t) = Real.sin (k * t) :=
  (evalCircle_exp_cos_sin k t).2

private lemma differentiable_evalCircle_exp (p : MvPolynomial (Fin 2) ℚ) :
    Differentiable ℝ (fun t : ℝ => evalCircle p (Circle.exp t)) := by
  have h1 : Differentiable ℝ (fun t : ℝ => Real.cos t) := Real.differentiable_cos
  have h2 : Differentiable ℝ (fun t : ℝ => Real.sin t) := Real.differentiable_sin
  have heq : (fun t : ℝ => evalCircle p (Circle.exp t)) =
      fun t : ℝ => MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![Real.cos t, Real.sin t] p := by
    ext t
    have hre : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
      rw [Circle.coe_exp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
      rw [Circle.coe_exp, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [evalCircle, hre, him]
  rw [heq]
  clear heq
  induction p using MvPolynomial.induction_on with
  | C q =>
    simp_rw [MvPolynomial.eval₂_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp_rw [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp_rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    fin_cases i
    · exact hp.mul h1
    · exact hp.mul h2

/- ### Part 2: Smoothness and nowhere-zero velocity of `γ ∘ Circle.exp` -/

private lemma periodic_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {T : ℝ} (h : Function.Periodic f T) :
    Function.Periodic (deriv f) T := by
  intro t
  have h1 : (fun x => f (x + T)) = f := funext h
  have h2 := deriv_comp_add_const f T t
  rw [h1] at h2
  exact h2.symm

private lemma contMDiff_exp_circle : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 1) ∞ Circle.exp :=
  contMDiff_circleExp

private lemma contDiff_gamma_comp_exp {γ : Circle → ℝ²}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) :
    ContDiff ℝ ∞ (γ ∘ Circle.exp) := by
  have hcmd : ContMDiff (𝓘(ℝ, ℝ)) (𝓡 2) ∞ (γ ∘ Circle.exp) :=
    hγ.contMDiff.comp contMDiff_exp_circle
  exact contMDiff_iff_contDiff.mp hcmd

private lemma velocity_ne_zero {γ : Circle → ℝ²}
    (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) (t : ℝ) :
    deriv (γ ∘ Circle.exp) t ≠ 0 := by
  haveI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  intro hzero
  obtain ⟨F, _, _, himm⟩ := hγ.isImmersion
  obtain ⟨φ, ψ, hφ_src, hψ_src, hφ_mem, hψ_mem, hsub, equiv, hEq⟩ := himm (Circle.exp t)
  have hφ_open : IsOpen φ.source := φ.open_source
  have hψ_open : IsOpen ψ.source := ψ.open_source
  have hexp_cont : Continuous Circle.exp := contMDiff_exp_circle.continuous
  -- `φ ∘ Circle.exp` is differentiable at `t`
  have hγexp_diff : DifferentiableAt ℝ (γ ∘ Circle.exp) t :=
    ((contDiff_gamma_comp_exp hγ).differentiable (by simp)) t
  have hγexp_has : HasDerivAt (γ ∘ Circle.exp) 0 t := by
    rw [← hzero]; exact hγexp_diff.hasDerivAt
  -- `ψ : ℝ² → ℝ²` is smooth on `ψ.source`
  have hψ_cd : ContDiffAt ℝ ∞ ψ (γ (Circle.exp t)) := by
    have h1 : ContMDiffOn (𝓡 2) (𝓡 2) ∞ ψ ψ.source :=
      contMDiffOn_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞) hψ_mem
    exact contMDiffAt_iff_contDiffAt.mp (h1.contMDiffAt (hψ_open.mem_nhds hψ_src))
  have hproj_diff : DifferentiableAt ℝ (fun y : ℝ² => (equiv.symm (ψ y)).1) (γ (Circle.exp t)) :=
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) F).comp
      equiv.symm.toContinuousLinearMap).differentiableAt.comp (γ (Circle.exp t))
      (hψ_cd.differentiableAt (by simp))
  have hcomp_has : HasDerivAt (fun s : ℝ => (equiv.symm (ψ (γ (Circle.exp s)))).1) 0 t := by
    have h1 := hproj_diff.hasFDerivAt.comp_hasDerivAt t hγexp_has
    rw [ContinuousLinearMap.map_zero] at h1
    exact h1
  -- On a neighborhood of `t`, `(equiv.symm (ψ (γ (Circle.exp s)))).1 = φ (Circle.exp s)`
  have hev : (fun s : ℝ => (equiv.symm (ψ (γ (Circle.exp s)))).1) =ᶠ[𝓝 t]
      fun s : ℝ => φ (Circle.exp s) := by
    filter_upwards [hexp_cont.continuousAt.preimage_mem_nhds (hφ_open.mem_nhds hφ_src)] with s hs
    have htgt : φ (Circle.exp s) ∈ (φ.extend (𝓡 1)).target := by
      simpa using φ.map_source hs
    have he := hEq htgt
    simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, id_eq, φ.left_inv hs] at he
    rw [he, equiv.symm_apply_apply]
  have hφexp_has : HasDerivAt (fun s : ℝ => φ (Circle.exp s)) 0 t :=
    hcomp_has.congr_of_eventuallyEq hev.symm
  -- Compose with `((↑) : Circle → ℂ) ∘ φ.symm`, which is smooth at `φ (Circle.exp t)`
  have hcoe_cd : ContDiffAt ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 1) => ((φ.symm u : Circle) : ℂ))
      (φ (Circle.exp t)) := by
    let c : Circle → ℂ := (↑)
    have hcoe_m : ContMDiff (𝓡 1) (𝓘(ℝ, ℂ)) ∞ c := contMDiff_coe_sphere
    have hφ_symm_m : ContMDiffAt (𝓡 1) (𝓡 1) ∞ φ.symm (φ (Circle.exp t)) := by
      have h1 := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞) hφ_mem
      exact h1.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hφ_src))
    have hcomp_m : ContMDiffAt (𝓡 1) (𝓘(ℝ, ℂ)) ∞ (c ∘ φ.symm) (φ (Circle.exp t)) :=
      hcoe_m.contMDiffAt.comp (φ (Circle.exp t)) hφ_symm_m
    exact contMDiffAt_iff_contDiffAt.mp hcomp_m
  have hcexp_has : HasDerivAt (fun s : ℝ => ((φ.symm (φ (Circle.exp s)) : Circle) : ℂ)) 0 t := by
    have h1 := (hcoe_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hφexp_has
    rw [ContinuousLinearMap.map_zero] at h1
    exact h1
  have hev2 : (fun s : ℝ => ((φ.symm (φ (Circle.exp s)) : Circle) : ℂ)) =ᶠ[𝓝 t]
      fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) := by
    filter_upwards [hexp_cont.continuousAt.preimage_mem_nhds (hφ_open.mem_nhds hφ_src)] with s hs
    rw [φ.left_inv hs, Circle.coe_exp]
  have h0 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I)) 0 t :=
    hcexp_has.congr_of_eventuallyEq hev2.symm
  have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I).cexp
  exact mul_ne_zero (Complex.exp_ne_zero _) Complex.I_ne_zero (h1.unique h0)

/- ### Part 3: Rational trigonometric polynomial C¹ approximation of a 2π-periodic C¹ function -/

private lemma periodic_two_pi_comp_exp {α : Type*} (h : Circle → α) :
    Function.Periodic (h ∘ Circle.exp) (2 * Real.pi) := by
  intro t
  change h (Circle.exp (t + 2 * Real.pi)) = h (Circle.exp t)
  congr 1
  exact Circle.exp_add_two_pi t

private lemma approx_real_trig_poly_of_periodic {g : ℝ → ℝ}
    (hg_diff : ContDiff ℝ 1 g) (hg_per : Function.Periodic g (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin 2) ℚ,
      (∀ t : ℝ, |evalCircle p (Circle.exp t) - g t| ≤ ε) ∧
      (∀ t : ℝ, |deriv (fun s => evalCircle p (Circle.exp s)) t - deriv g t| ≤ ε) := by
  have hT : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hg'_cont : Continuous (deriv g) := hg_diff.continuous_deriv le_rfl
  have hg'_per : Function.Periodic (deriv g) (2 * Real.pi) := periodic_deriv hg_per
  -- Lift `deriv g` to `C(AddCircle (2 * π), ℂ)`
  let Gfun : AddCircle (2 * Real.pi) → ℂ :=
    Quotient.lift (fun t : ℝ => ((deriv g t : ℝ) : ℂ)) (by
      intro a b hab
      have hab' : -a + b ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
        QuotientAddGroup.eq.mp (Quotient.sound hab)
      rw [AddSubgroup.mem_zmultiples_iff] at hab'
      obtain ⟨k, hk⟩ := hab'
      have hba : b = a + (k : ℝ) * (2 * Real.pi) := by
        have hk' : (k : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hk
        linarith
      rw [hba]
      exact congrArg Complex.ofReal (hg'_per.int_mul k a).symm)
  let G : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨Gfun, continuous_quot_lift _ (Complex.continuous_ofReal.comp hg'_cont)⟩
  have hG_apply (t : ℝ) : G (t : AddCircle (2 * Real.pi)) = ((deriv g t : ℝ) : ℂ) := rfl
  -- Approximate `G` uniformly within `δ := ε / (20 * π)` by a finite complex Fourier sum
  set δ : ℝ := ε / (20 * Real.pi)
  have hδ : 0 < δ := by positivity
  have hmem : G ∈ (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨F, hF_mem, hF_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  change F ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))) at hF_mem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hF_mem
  obtain ⟨c, hc⟩ := hF_mem
  -- Choose `N : ℕ` so that `c.support ⊆ Icc (-N : ℤ) N`
  let N : ℕ := c.support.sup (fun k : ℤ => k.natAbs)
  have hsupp : ∀ k ∈ c.support, k.natAbs ≤ N := fun k hk => Finset.le_sup (f := Int.natAbs) hk
  -- Extract real coefficients `a₀` and `a k, b k` for `1 ≤ k ≤ N`
  let a₀ : ℝ := (c 0).re
  let a (k : ℕ) : ℝ := (c (k : ℤ) + c (-(k : ℤ))).re
  let b (k : ℕ) : ℝ := -(c (k : ℤ) - c (-(k : ℤ))).im
  let q (t : ℝ) : ℝ :=
    a₀ + ∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * t) + b k * Real.sin (k * t))
  have hF_re (t : ℝ) : (F (t : AddCircle (2 * Real.pi))).re = q t := by
    have hFeval : F (t : AddCircle (2 * Real.pi)) =
        ∑ k ∈ c.support, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (2 * Real.pi : ℂ)) := by
      rw [← hc]
      simp [Finsupp.sum, ContinuousMap.coe_sum, fourier_coe_apply, mul_div_assoc]
    have hsimp (k : ℤ) :
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (2 * Real.pi : ℂ)) =
        Complex.exp ((k * t : ℝ) * Complex.I) := by
      congr 1
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      field_simp [hpi]
      push_cast; ring
    have hFsum' : F (t : AddCircle (2 * Real.pi)) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * Complex.exp ((k * t : ℝ) * Complex.I) := by
      rw [hFeval]
      calc ∑ k ∈ c.support, c k * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ) / (2 * Real.pi : ℂ))
          = ∑ k ∈ c.support, c k * Complex.exp ((k * t : ℝ) * Complex.I) :=
            Finset.sum_congr rfl fun k _ => by rw [hsimp]
        _ = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), c k * Complex.exp ((k * t : ℝ) * Complex.I) := by
            refine Finset.sum_subset (fun k hk => ?_) (fun k _ hk => ?_)
            · have hle := hsupp k hk; rw [Finset.mem_Icc]; omega
            · simp [Finsupp.notMem_support_iff.mp hk]
    rw [hFsum', Complex.re_sum]
    -- Split `Icc (-N) N` into `0` and pairs `(k, -k)` for `k ∈ Icc 1 N`
    have hsplit : ∀ (f : ℤ → ℝ),
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f k =
        f 0 + ∑ k ∈ Finset.Icc 1 N, (f (k : ℤ) + f (-(k : ℤ))) := by
      intro f
      induction N with
      | zero => simp
      | succ m ih =>
        have h1 : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
            insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hn1 : ((m + 1 : ℕ) : ℤ) ∉ insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]; omega
        have hn2 : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
          simp only [Finset.mem_Icc]; omega
        rw [h1, Finset.sum_insert hn1, Finset.sum_insert hn2, ih,
          Finset.sum_Icc_succ_top (show 1 ≤ m + 1 by omega)]
        ring
    rw [hsplit]
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, a₀]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp_pos : Complex.exp ((((k : ℤ) * t : ℝ) : ℂ) * Complex.I) =
        (Real.cos ((k : ℝ) * t) : ℂ) + (Real.sin ((k : ℝ) * t) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; rfl
    have hexp_neg : Complex.exp ((((-(k : ℤ)) * t : ℝ) : ℂ) * Complex.I) =
        (Real.cos ((k : ℝ) * t) : ℂ) - (Real.sin ((k : ℝ) * t) : ℂ) * Complex.I := by
      have h1 : (((-(k : ℤ)) * t : ℝ) : ℂ) = -(((k : ℝ) * t : ℝ) : ℂ) := by push_cast; ring
      rw [h1, neg_mul, Complex.exp_neg, Complex.exp_mul_I]
      have h2 : (Complex.cos (((k : ℝ) * t : ℝ) : ℂ) + Complex.sin (((k : ℝ) * t : ℝ) : ℂ) * Complex.I)⁻¹ =
          Complex.cos (((k : ℝ) * t : ℝ) : ℂ) - Complex.sin (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        rw [← Complex.exp_mul_I, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I,
          Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        ring
      rw [h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hexp_pos, Int.cast_neg, hexp_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, a, b]
    ring
  have hq_close (t : ℝ) : |q t - deriv g t| ≤ δ := by
    have hd : dist (G (t : AddCircle (2 * Real.pi))) (F (t : AddCircle (2 * Real.pi))) < δ := by
      have h1 := ContinuousMap.dist_apply_le_dist (t : AddCircle (2 * Real.pi)) (f := G) (g := F)
      exact h1.trans_lt hF_dist
    rw [Complex.dist_eq, hG_apply t] at hd
    have hre : |(((deriv g t : ℝ) : ℂ) - F (t : AddCircle (2 * Real.pi))).re| ≤
        ‖((deriv g t : ℝ) : ℂ) - F (t : AddCircle (2 * Real.pi))‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.ofReal_re, hF_re t, abs_sub_comm] at hre
    exact hre.trans hd.le
  -- Bound `|a₀| ≤ δ` by integrating `q - deriv g` over `[0, 2π]`
  have ha₀_le : |a₀| ≤ δ := by
    have hint_g' : ∫ t in (0 : ℝ)..(2 * Real.pi), deriv g t = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hg_diff.differentiable one_ne_zero x)
        (hg'_cont.intervalIntegrable _ _)]
      have := hg_per 0
      rw [zero_add] at this
      linarith
    have hint_cos (k : ℕ) (hk : 1 ≤ k) : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t) = 0 := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hder : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (k : ℝ)
        have h2 := (Real.hasDerivAt_sin ((k : ℝ) * x)).comp x h1
        simpa [hk0] using h2.div_const (k : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * k)
      simp [hsin]
    have hint_sin (k : ℕ) (hk : 1 ≤ k) : ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((k : ℝ) * t) = 0 := by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hder : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ => -Real.cos ((k : ℝ) * t) / (k : ℝ)) (Real.sin ((k : ℝ) * x)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) x := by
          simpa using (hasDerivAt_id x).const_mul (k : ℝ)
        have h2 := ((Real.hasDerivAt_cos ((k : ℝ) * x)).comp x h1).neg
        simpa [hk0] using h2.div_const (k : ℝ)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [Real.cos_nat_mul_two_pi]
    have hint_q : ∫ t in (0 : ℝ)..(2 * Real.pi), q t = 2 * Real.pi * a₀ := by
      dsimp only [q]
      rw [intervalIntegral.integral_add intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_finset_sum (fun k _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hzero : ∑ k ∈ Finset.Icc 1 N,
          ∫ t in (0 : ℝ)..(2 * Real.pi), (a k * Real.cos (k * t) + b k * Real.sin (k * t)) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            hint_cos k hk1, hint_sin k hk1]
        ring
      rw [hzero, add_zero]
    have hdiff_int : ∫ t in (0 : ℝ)..(2 * Real.pi), (q t - deriv g t) = 2 * Real.pi * a₀ := by
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
            (hg'_cont.intervalIntegrable _ _), hint_q, hint_g', sub_zero]
    have hbound : |∫ t in (0 : ℝ)..(2 * Real.pi), (q t - deriv g t)| ≤ δ * |2 * Real.pi - 0| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => q t - deriv g t) (a := 0) (b := 2 * Real.pi) (C := δ)
        (fun t _ => by simpa [Real.norm_eq_abs] using hq_close t)
      simpa [Real.norm_eq_abs] using h
    rw [hdiff_int, sub_zero, abs_mul, abs_of_pos Real.two_pi_pos] at hbound
    nlinarith [Real.two_pi_pos]
  -- Drop `a₀` and integrate term-by-term
  let c₀_real : ℝ := g 0 + ∑ k ∈ Finset.Icc 1 N, b k / (k : ℝ)
  let α_real (k : ℕ) : ℝ := -(b k / (k : ℝ))
  let β_real (k : ℕ) : ℝ := a k / (k : ℝ)
  let Q (t : ℝ) : ℝ :=
    c₀_real + ∑ k ∈ Finset.Icc 1 N, (α_real k * Real.cos (k * t) + β_real k * Real.sin (k * t))
  have hQ_deriv (t : ℝ) :
      HasDerivAt Q (∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * t) + b k * Real.sin (k * t))) t := by
    have hsum : HasDerivAt
        (fun s => ∑ k ∈ Finset.Icc 1 N, (α_real k * Real.cos (k * s) + β_real k * Real.sin (k * s)))
        (∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * t) + b k * Real.sin (k * t))) t := by
      apply HasDerivAt.fun_sum
      intro k hk
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      have hkt : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have hc1 : HasDerivAt (fun s => α_real k * Real.cos ((k : ℝ) * s))
          (α_real k * (-Real.sin ((k : ℝ) * t) * (k : ℝ))) t :=
        ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t hkt).const_mul _
      have hs1 : HasDerivAt (fun s => β_real k * Real.sin ((k : ℝ) * s))
          (β_real k * (Real.cos ((k : ℝ) * t) * (k : ℝ))) t :=
        ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hkt).const_mul _
      refine (hc1.fun_add hs1).congr_deriv ?_
      dsimp only [α_real, β_real]
      field_simp [hk0]
      ring
    exact hsum.const_add c₀_real
  have hQ0 : Q 0 = g 0 := by
    dsimp only [Q, c₀_real, α_real, β_real]
    simp [Finset.sum_neg_distrib]
  have hQ'_close (t : ℝ) : |deriv Q t - deriv g t| ≤ 2 * δ := by
    rw [(hQ_deriv t).deriv]
    have h1 : (∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * t) + b k * Real.sin (k * t))) - deriv g t =
        (q t - deriv g t) - a₀ := by dsimp only [q]; ring
    rw [h1]
    exact (abs_sub _ _).trans (by linarith [hq_close t, ha₀_le])
  have hQ_per : Function.Periodic Q (2 * Real.pi) := by
    intro t
    dsimp only [Q]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, show (k : ℝ) * (2 * Real.pi) = ((k : ℕ) : ℝ) * (2 * Real.pi) from rfl]
    rw [Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  have hQ_close (t : ℝ) : |Q t - g t| ≤ 4 * Real.pi * δ := by
    -- Reduce to `s ∈ [0, 2π]` by periodicity
    let s : ℝ := t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi)
    have hs0 : 0 ≤ s := by
      dsimp only [s]
      have := Int.floor_le (t / (2 * Real.pi))
      have h2 := mul_le_mul_of_nonneg_right this Real.two_pi_pos.le
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2
      linarith
    have hs2pi : s ≤ 2 * Real.pi := by
      dsimp only [s]
      have := Int.lt_floor_add_one (t / (2 * Real.pi))
      have h2 := mul_lt_mul_of_pos_right this Real.two_pi_pos
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2
      linarith
    have hQs : Q t = Q s := by
      have ht : t = s + ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by dsimp only [s]; ring
      rw [ht]; exact hQ_per.int_mul _ _
    have hgs : g t = g s := by
      have ht : t = s + ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by dsimp only [s]; ring
      rw [ht]; exact hg_per.int_mul _ _
    rw [hQs, hgs]
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x => Q x - g x)
      (f' := fun x => (∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * x) + b k * Real.sin (k * x))) - deriv g x)
      (s := Set.Icc 0 (2 * Real.pi)) (C := 2 * δ)
      (fun x _ => ((hQ_deriv x).fun_sub (hg_diff.differentiable one_ne_zero x).hasDerivAt).hasDerivWithinAt)
      (fun x _ => by simpa [Real.norm_eq_abs, (hQ_deriv x).deriv] using hQ'_close x)
      (convex_Icc 0 (2 * Real.pi)) ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨hs0, hs2pi⟩
    simp only [Real.norm_eq_abs, hQ0, sub_self, sub_zero, abs_of_nonneg hs0] at hmv
    nlinarith [Real.two_pi_pos]
  -- Round real coefficients to `ℚ` within `η := δ / (4 * (N + 1) ^ 2)`
  set η : ℝ := δ / (4 * ((N + 1 : ℕ) : ℝ) ^ 2)
  have hη : 0 < η := by positivity
  obtain ⟨c₀_q, hc₀_lo, hc₀_hi⟩ := exists_rat_btwn (show c₀_real - η < c₀_real + η by linarith)
  have hα_ex : ∀ k : ℕ, ∃ r : ℚ, |((r : ℝ) - α_real k)| < η := fun k => by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show α_real k - η < α_real k + η by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  have hβ_ex : ∀ k : ℕ, ∃ r : ℚ, |((r : ℝ) - β_real k)| < η := fun k => by
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (show β_real k - η < β_real k + η by linarith)
    exact ⟨r, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose α_q hα_q using hα_ex
  choose β_q hβ_q using hβ_ex
  let p : MvPolynomial (Fin 2) ℚ :=
    MvPolynomial.C c₀_q +
      ∑ k ∈ Finset.Icc 1 N, (MvPolynomial.C (α_q k) * cosPoly k + MvPolynomial.C (β_q k) * cosPoly.sinPoly k)
  have hp_eval (t : ℝ) : evalCircle p (Circle.exp t) =
      (c₀_q : ℝ) + ∑ k ∈ Finset.Icc 1 N, ((α_q k : ℝ) * Real.cos (k * t) + (β_q k : ℝ) * Real.sin (k * t)) := by
    simp only [p, evalCircle, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, eq_ratCast]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im]
          (cosPoly k) = Real.cos (k * t) from evalCircle_cos k t,
        show MvPolynomial.eval₂ (algebraMap ℚ ℝ) ![((Circle.exp t : Circle) : ℂ).re, ((Circle.exp t : Circle) : ℂ).im]
          (cosPoly.sinPoly k) = Real.sin (k * t) from evalCircle_sin k t]
  have hp_deriv (t : ℝ) :
      HasDerivAt (fun s => evalCircle p (Circle.exp s))
        (∑ k ∈ Finset.Icc 1 N,
          (-((α_q k : ℝ) * (k : ℝ)) * Real.sin (k * t) + ((β_q k : ℝ) * (k : ℝ)) * Real.cos (k * t))) t := by
    have hfun : (fun s => evalCircle p (Circle.exp s)) =
        fun s => (c₀_q : ℝ) + ∑ k ∈ Finset.Icc 1 N, ((α_q k : ℝ) * Real.cos (k * s) + (β_q k : ℝ) * Real.sin (k * s)) :=
      funext hp_eval
    rw [hfun]
    have hsum : HasDerivAt
        (fun s => ∑ k ∈ Finset.Icc 1 N, ((α_q k : ℝ) * Real.cos (k * s) + (β_q k : ℝ) * Real.sin (k * s)))
        (∑ k ∈ Finset.Icc 1 N,
          (-((α_q k : ℝ) * (k : ℝ)) * Real.sin (k * t) + ((β_q k : ℝ) * (k : ℝ)) * Real.cos (k * t))) t := by
      apply HasDerivAt.fun_sum
      intro k _
      have hkt : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      have hc1 := ((Real.hasDerivAt_cos ((k : ℝ) * t)).comp t hkt).const_mul (α_q k : ℝ)
      have hs1 := ((Real.hasDerivAt_sin ((k : ℝ) * t)).comp t hkt).const_mul (β_q k : ℝ)
      exact (hc1.fun_add hs1).congr_deriv (by ring)
    exact hsum.const_add (c₀_q : ℝ)
  have hc₀_abs : |(c₀_q : ℝ) - c₀_real| < η := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  have hN_card : (Finset.Icc 1 N).card = N := by simp
  have hsum_err : η + 2 * (N : ℝ) * η ≤ δ := by
    have h1 : (1 + 2 * (N : ℝ)) ≤ 4 * ((N + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hden : (0 : ℝ) < 4 * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc η + 2 * (N : ℝ) * η = (1 + 2 * (N : ℝ)) * η := by ring
      _ ≤ (4 * ((N + 1 : ℕ) : ℝ) ^ 2) * (δ / (4 * ((N + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 hη.le
      _ = δ := by field_simp [hden.ne']
  have hsum_err_d : 2 * (N : ℝ) * (N : ℝ) * η ≤ δ := by
    have h1 : 2 * (N : ℝ) * (N : ℝ) ≤ 4 * ((N + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; nlinarith
    have hden : (0 : ℝ) < 4 * ((N + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc 2 * (N : ℝ) * (N : ℝ) * η
        ≤ (4 * ((N + 1 : ℕ) : ℝ) ^ 2) * (δ / (4 * ((N + 1 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right h1 hη.le
      _ = δ := by field_simp [hden.ne']
  refine ⟨p, fun t => ?_, fun t => ?_⟩
  · have h1 : |evalCircle p (Circle.exp t) - Q t| ≤ δ := by
      rw [hp_eval t]
      have hsub : ((c₀_q : ℝ) + ∑ k ∈ Finset.Icc 1 N, ((α_q k : ℝ) * Real.cos (k * t) + (β_q k : ℝ) * Real.sin (k * t))) - Q t =
          ((c₀_q : ℝ) - c₀_real) + ∑ k ∈ Finset.Icc 1 N,
            (((α_q k : ℝ) - α_real k) * Real.cos (k * t) + ((β_q k : ℝ) - β_real k) * Real.sin (k * t)) := by
        dsimp only [Q]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsub]
      have h2 : |∑ k ∈ Finset.Icc 1 N,
          (((α_q k : ℝ) - α_real k) * Real.cos (k * t) + ((β_q k : ℝ) - β_real k) * Real.sin (k * t))| ≤
          2 * (N : ℝ) * η := by
        calc _ ≤ ∑ k ∈ Finset.Icc 1 N,
              |((α_q k : ℝ) - α_real k) * Real.cos (k * t) + ((β_q k : ℝ) - β_real k) * Real.sin (k * t)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.Icc 1 N, (2 * η) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hc := abs_cos_le_one ((k : ℝ) * t)
              have hs := abs_sin_le_one ((k : ℝ) * t)
              have hA : |((α_q k : ℝ) - α_real k) * Real.cos (k * t)| ≤ η := by
                rw [abs_mul]
                calc |(α_q k : ℝ) - α_real k| * |Real.cos (k * t)|
                    ≤ η * 1 := mul_le_mul (hα_q k).le hc (abs_nonneg _) hη.le
                  _ = η := mul_one _
              have hB : |((β_q k : ℝ) - β_real k) * Real.sin (k * t)| ≤ η := by
                rw [abs_mul]
                calc |(β_q k : ℝ) - β_real k| * |Real.sin (k * t)|
                    ≤ η * 1 := mul_le_mul (hβ_q k).le hs (abs_nonneg _) hη.le
                  _ = η := mul_one _
              exact (abs_add_le _ _).trans (by linarith)
          _ = 2 * (N : ℝ) * η := by simp [hN_card]; ring
      exact (abs_add_le _ _).trans (by linarith)
    have htri := abs_sub_le (evalCircle p (Circle.exp t)) (Q t) (g t)
    have hpi : 4 * Real.pi * δ + δ ≤ ε := by
      dsimp only [δ]
      have hpi_gt : (1 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      field_simp [Real.pi_pos.ne']
      nlinarith
    linarith [hQ_close t]
  · have h1 : |deriv (fun s => evalCircle p (Circle.exp s)) t - deriv Q t| ≤ δ := by
      rw [(hp_deriv t).deriv, (hQ_deriv t).deriv]
      have hsub : (∑ k ∈ Finset.Icc 1 N,
          (-((α_q k : ℝ) * (k : ℝ)) * Real.sin (k * t) + ((β_q k : ℝ) * (k : ℝ)) * Real.cos (k * t))) -
          (∑ k ∈ Finset.Icc 1 N, (a k * Real.cos (k * t) + b k * Real.sin (k * t))) =
          ∑ k ∈ Finset.Icc 1 N,
            (-((α_q k : ℝ) - α_real k) * (k : ℝ) * Real.sin (k * t) +
             ((β_q k : ℝ) - β_real k) * (k : ℝ) * Real.cos (k * t)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
        dsimp only [α_real, β_real]
        field_simp [hk0]
        ring
      rw [hsub]
      calc _ ≤ ∑ k ∈ Finset.Icc 1 N,
            |-((α_q k : ℝ) - α_real k) * (k : ℝ) * Real.sin (k * t) +
              ((β_q k : ℝ) - β_real k) * (k : ℝ) * Real.cos (k * t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 N, (2 * (N : ℝ) * η) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkN : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hk).2
            have hA : |-((α_q k : ℝ) - α_real k) * (k : ℝ) * Real.sin (k * t)| ≤ (N : ℝ) * η := by
              rw [abs_mul, abs_mul, abs_neg, show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
              calc |(α_q k : ℝ) - α_real k| * (k : ℝ) * |Real.sin (k * t)|
                  ≤ (η * (N : ℝ)) * 1 :=
                    mul_le_mul (mul_le_mul (hα_q k).le hkN (Nat.cast_nonneg k) hη.le)
                      (abs_sin_le_one _) (abs_nonneg _) (by positivity)
                _ = (N : ℝ) * η := by ring
            have hB : |((β_q k : ℝ) - β_real k) * (k : ℝ) * Real.cos (k * t)| ≤ (N : ℝ) * η := by
              rw [abs_mul, abs_mul, show |(k : ℝ)| = (k : ℝ) from abs_of_nonneg (Nat.cast_nonneg k)]
              calc |(β_q k : ℝ) - β_real k| * (k : ℝ) * |Real.cos (k * t)|
                  ≤ (η * (N : ℝ)) * 1 :=
                    mul_le_mul (mul_le_mul (hβ_q k).le hkN (Nat.cast_nonneg k) hη.le)
                      (abs_cos_le_one _) (abs_nonneg _) (by positivity)
                _ = (N : ℝ) * η := by ring
            exact (abs_add_le _ _).trans (by linarith)
        _ = 2 * (N : ℝ) * (N : ℝ) * η := by simp [hN_card]; ring
        _ ≤ δ := hsum_err_d
    have htri := abs_sub_le (deriv (fun s => evalCircle p (Circle.exp s)) t) (deriv Q t) (deriv g t)
    have h3δ : 3 * δ ≤ ε := by
      dsimp only [δ]
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith [hQ'_close t]

/- ### Part 4: Bi-Lipschitz chord bound for C¹-close approximants to a smooth embedding -/

private lemma dist_circle_exp_le (s t : ℝ) :
    dist (Circle.exp s) (Circle.exp t) ≤ |s - t| := by
  change dist ((Circle.exp s : Circle) : ℂ) ((Circle.exp t : Circle) : ℂ) ≤ |s - t|
  rw [Complex.dist_eq, Circle.coe_exp, Circle.coe_exp]
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
    (f' := fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) * Complex.I)
    (s := Set.univ) (C := 1)
    (fun x _ => by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) (1 * Complex.I) x :=
        (Complex.ofRealCLM.hasDerivAt).mul_const Complex.I
      exact (by simpa using h1.cexp : HasDerivAt _ _ x).hasDerivWithinAt)
    (fun x _ => by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I])
    convex_univ (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using hmv

private lemma exists_short_arc_rep (x y : Circle) :
    ∃ s t : ℝ, Circle.exp s = x ∧ Circle.exp t = y ∧ |s - t| ≤ Real.pi := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective x
  obtain ⟨t₀, rfl⟩ := Circle.exp_surjective y
  let k : ℤ := round ((t₀ - s) / (2 * Real.pi))
  let t : ℝ := t₀ - k * (2 * Real.pi)
  refine ⟨s, t, rfl, ?_, ?_⟩
  · have h : t₀ = t + k * (2 * Real.pi) := by dsimp only [t]; ring
    rw [h]
    exact (Circle.periodic_exp.int_mul k t).symm
  · have hr := abs_sub_round ((t₀ - s) / (2 * Real.pi))
    have hst : |s - t| = |(t₀ - s) / (2 * Real.pi) - (k : ℝ)| * (2 * Real.pi) := by
      have h1 : s - t = -(((t₀ - s) / (2 * Real.pi) - (k : ℝ)) * (2 * Real.pi)) := by
        dsimp only [t]; field_simp [Real.two_pi_pos.ne']; ring
      rw [h1, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
    rw [hst]
    nlinarith [Real.two_pi_pos]

private lemma dist_circle_ge_of_arc {s t : ℝ} (hle : |s - t| ≤ Real.pi) :
    (2 / Real.pi) * |s - t| ≤ dist (Circle.exp s) (Circle.exp t) := by
  change (2 / Real.pi) * |s - t| ≤ dist ((Circle.exp s : Circle) : ℂ) ((Circle.exp t : Circle) : ℂ)
  rw [Complex.dist_eq, Circle.coe_exp, Circle.coe_exp]
  have hnorm : ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ =
      2 * |Real.sin ((s - t) / 2)| := by
    have hfac : Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
        Complex.exp ((((s + t) / 2 : ℝ) : ℂ) * Complex.I) *
          (2 * Complex.I * (Real.sin ((s - t) / 2) : ℂ)) := by
      rw [Complex.ofReal_sin]
      have h1 : Complex.exp ((s : ℂ) * Complex.I) =
          Complex.exp ((((s + t) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((s - t) / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : Complex.exp ((t : ℂ) * Complex.I) =
          Complex.exp ((((s + t) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (-((((s - t) / 2 : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, h2, ← mul_sub, Complex.sin]
      have hI : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      field_simp [hI]
      congr 1
      rw [Complex.I_sq]
      ring
    rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hhalf : |(s - t) / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hsin := Real.mul_le_sin (abs_nonneg ((s - t) / 2)) hhalf
  have hsin_eq : Real.sin |(s - t) / 2| = |Real.sin ((s - t) / 2)| := by
    rcases le_or_gt 0 ((s - t) / 2) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [abs_of_nonneg h]))]
    · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos]
      have h1 : 0 ≤ -((s - t) / 2) := by linarith
      have h2 : -((s - t) / 2) ≤ Real.pi := by linarith [abs_of_neg h]
      have h3 := Real.sin_nonneg_of_nonneg_of_le_pi h1 h2
      rw [Real.sin_neg] at h3
      linarith
  have hsin' : (2 / Real.pi) * |(s - t) / 2| ≤ |Real.sin ((s - t) / 2)| := hsin_eq ▸ hsin
  rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hsin'
  linarith

private lemma chord_bound_of_close {γ : Circle → ℝ²} (hγ : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ γ) :
    ∃ ε₀ m : ℝ, 0 < ε₀ ∧ 0 < m ∧
      ∀ (f : Circle → ℝ²), Differentiable ℝ (f ∘ Circle.exp) →
        (∀ z : Circle, dist (f z) (γ z) ≤ ε₀) →
        (∀ t : ℝ, ‖deriv (f ∘ Circle.exp) t - deriv (γ ∘ Circle.exp) t‖ ≤ ε₀) →
        ∀ x y : Circle, m * dist x y ≤ dist (f x) (f y) := by
  let vel := deriv (γ ∘ Circle.exp)
  have hvel_cont : Continuous vel := (contDiff_gamma_comp_exp hγ).continuous_deriv (by simp)
  have hvel_per : Function.Periodic vel (2 * Real.pi) := periodic_deriv (periodic_two_pi_comp_exp γ)
  have hvel_nz : ∀ t, vel t ≠ 0 := velocity_ne_zero hγ
  -- Minimum speed `v₀ > 0` on `[0, 2π]`
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr Real.two_pi_pos.le) (hvel_cont.norm.continuousOn)
  set v₀ : ℝ := ‖vel t₀‖
  have hv₀ : 0 < v₀ := norm_pos_iff.mpr (hvel_nz t₀)
  have hvel_ge (t : ℝ) : v₀ ≤ ‖vel t‖ := by
    let s : ℝ := t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi)
    have hs0 : 0 ≤ s := by
      dsimp only [s]
      have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi))) Real.two_pi_pos.le
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
    have hs2pi : s ≤ 2 * Real.pi := by
      dsimp only [s]
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi))) Real.two_pi_pos
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
    have hvs : vel t = vel s := by
      have ht : t = s + ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi) := by dsimp only [s]; ring
      rw [ht]; exact hvel_per.int_mul _ _
    rw [hvs]
    exact ht₀ ⟨hs0, hs2pi⟩
  -- Uniform continuity of `vel` on `ℝ` (via `[-2π, 4π]`)
  have huc := (isCompact_Icc (a := -(2 * Real.pi)) (b := 4 * Real.pi)).uniformContinuousOn_of_continuous
    hvel_cont.continuousOn
  obtain ⟨δ₀, hδ₀, hδ₀_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (v₀ / 4) (by positivity)
  set δ : ℝ := min (δ₀ / 2) Real.pi
  have hδ : 0 < δ := by positivity
  have hvel_osc (s t : ℝ) (hst : |s - t| ≤ δ) : ‖vel s - vel t‖ ≤ v₀ / 4 := by
    let k : ℤ := ⌊t / (2 * Real.pi)⌋
    let t' : ℝ := t - k * (2 * Real.pi)
    let s' : ℝ := s - k * (2 * Real.pi)
    have ht'0 : 0 ≤ t' := by
      dsimp only [t']
      have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t / (2 * Real.pi))) Real.two_pi_pos.le
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
    have ht'2pi : t' ≤ 2 * Real.pi := by
      dsimp only [t']
      have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / (2 * Real.pi))) Real.two_pi_pos
      rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at h2; linarith
    have hs'_mem : s' ∈ Set.Icc (-(2 * Real.pi)) (4 * Real.pi) := by
      have : |s' - t'| ≤ Real.pi := by
        have h1 : s' - t' = s - t := by dsimp only [s', t']; ring
        rw [h1]; exact hst.trans (min_le_right _ _)
      rw [abs_le] at this
      constructor <;> linarith
    have ht'_mem : t' ∈ Set.Icc (-(2 * Real.pi)) (4 * Real.pi) := by
      constructor <;> linarith
    have hdist : dist s' t' < δ₀ := by
      rw [Real.dist_eq, show s' - t' = s - t by dsimp only [s', t']; ring]
      exact hst.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have hvs : vel s = vel s' := by
      rw [show s = s' + k * (2 * Real.pi) by dsimp only [s']; ring]
      exact hvel_per.int_mul _ _
    have hvt : vel t = vel t' := by
      rw [show t = t' + k * (2 * Real.pi) by dsimp only [t']; ring]
      exact hvel_per.int_mul _ _
    rw [hvs, hvt, ← dist_eq_norm]
    exact (hδ₀_uc s' hs'_mem t' ht'_mem hdist).le
  -- Compact separated set `K = {(x, y) | (2/π) * δ ≤ dist x y}`
  let K : Set (Circle × Circle) := {p | (2 / Real.pi) * δ ≤ dist p.1 p.2}
  have hK_comp : IsCompact K := (isClosed_le continuous_const continuous_dist).isCompact
  have hK_pos : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p ∈ K, c₀ ≤ dist (γ p.1) (γ p.2) := by
    by_cases hne : K.Nonempty
    · obtain ⟨p₀, hp₀K, hp₀min⟩ := hK_comp.exists_isMinOn hne
        ((hγ.isEmbedding.continuous.comp continuous_fst).dist
         (hγ.isEmbedding.continuous.comp continuous_snd)).continuousOn
      have hne_xy : p₀.1 ≠ p₀.2 := by
        intro heq
        have h1 : (2 / Real.pi) * δ ≤ dist p₀.1 p₀.2 := hp₀K
        rw [heq, dist_self] at h1
        have hpos : 0 < (2 / Real.pi) * δ := by positivity
        linarith
      have hc₀ : 0 < dist (γ p₀.1) (γ p₀.2) :=
        dist_pos.mpr (fun h => hne_xy (hγ.isEmbedding.injective h))
      exact ⟨dist (γ p₀.1) (γ p₀.2), hc₀, fun p hp => hp₀min hp⟩
    · exact ⟨1, one_pos, fun p hp => (hne ⟨p, hp⟩).elim⟩
  obtain ⟨c₀, hc₀, hc₀_le⟩ := hK_pos
  refine ⟨min (v₀ / 4) (c₀ / 4), min (v₀ / 2) (c₀ / 4), by positivity, by positivity, ?_⟩
  intro f hf_diff hf_pos hf_vel x y
  obtain ⟨s, t, rfl, rfl, hst_pi⟩ := exists_short_arc_rep x y
  by_cases hshort : |s - t| ≤ δ
  · -- Short arc: mean value inequality against `vel t`
    let G (u : ℝ) : ℝ² := f (Circle.exp u) - u • vel t
    have hG_der (u : ℝ) : HasDerivAt G (deriv (f ∘ Circle.exp) u - vel t) u := by
      simpa [G, Pi.sub_def] using (hf_diff u).hasDerivAt.sub ((hasDerivAt_id u).smul_const (vel t))
    have hG_bound : ∀ u ∈ Set.uIcc s t, ‖deriv (f ∘ Circle.exp) u - vel t‖ ≤ v₀ / 2 := by
      intro u hu
      have hut : |u - t| ≤ δ := by
        rw [Set.mem_uIcc] at hu
        rw [abs_le] at hshort ⊢
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have h1 := hf_vel u
      have h2 := hvel_osc u t hut
      have h3 : ‖deriv (f ∘ Circle.exp) u - vel t‖ ≤
          ‖deriv (f ∘ Circle.exp) u - vel u‖ + ‖vel u - vel t‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (deriv (f ∘ Circle.exp) u - vel u) (vel u - vel t)
      have h4 : min (v₀ / 4) (c₀ / 4) ≤ v₀ / 4 := min_le_left _ _
      linarith
    have hmv := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ => (hG_der u).hasDerivWithinAt) hG_bound Set.right_mem_uIcc Set.left_mem_uIcc
    have hsub : G s - G t = (f (Circle.exp s) - f (Circle.exp t)) - (s - t) • vel t := by
      dsimp only [G]; rw [sub_smul]; abel
    rw [hsub, Real.norm_eq_abs] at hmv
    have hnorm_vel : v₀ * |s - t| ≤ ‖(s - t) • vel t‖ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hvel_ge t) (abs_nonneg _)
    have htri : ‖(s - t) • vel t‖ ≤ ‖f (Circle.exp s) - f (Circle.exp t)‖ +
        ‖(f (Circle.exp s) - f (Circle.exp t)) - (s - t) • vel t‖ := by
      have h1 := norm_add_le (f (Circle.exp s) - f (Circle.exp t))
        ((s - t) • vel t - (f (Circle.exp s) - f (Circle.exp t)))
      rw [add_sub_cancel] at h1
      rw [norm_sub_rev ((s - t) • vel t)] at h1
      exact h1
    have hf_ge : (v₀ / 2) * |s - t| ≤ dist (f (Circle.exp s)) (f (Circle.exp t)) := by
      rw [dist_eq_norm]; linarith
    calc min (v₀ / 2) (c₀ / 4) * dist (Circle.exp s) (Circle.exp t)
        ≤ (v₀ / 2) * dist (Circle.exp s) (Circle.exp t) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg
      _ ≤ (v₀ / 2) * |s - t| := mul_le_mul_of_nonneg_left (dist_circle_exp_le s t) (by positivity)
      _ ≤ dist (f (Circle.exp s)) (f (Circle.exp t)) := hf_ge
  · -- Separated points: `(Circle.exp s, Circle.exp t) ∈ K`
    have hKmem : (Circle.exp s, Circle.exp t) ∈ K := by
      have h1 : δ < |s - t| := lt_of_not_ge hshort
      have h2 := dist_circle_ge_of_arc hst_pi
      have h3 : (2 / Real.pi) * δ ≤ (2 / Real.pi) * |s - t| :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
      exact h3.trans h2
    have hγ_ge : c₀ ≤ dist (γ (Circle.exp s)) (γ (Circle.exp t)) :=
      hc₀_le (Circle.exp s, Circle.exp t) hKmem
    have htri1 := dist_triangle (γ (Circle.exp s)) (f (Circle.exp s)) (γ (Circle.exp t))
    have htri2 := dist_triangle (f (Circle.exp s)) (f (Circle.exp t)) (γ (Circle.exp t))
    have hf1 := (hf_pos (Circle.exp s)).trans (min_le_right _ _)
    have hf2 := (hf_pos (Circle.exp t)).trans (min_le_right _ _)
    rw [dist_comm (γ (Circle.exp s)) (f (Circle.exp s))] at htri1
    have hf_ge : c₀ / 2 ≤ dist (f (Circle.exp s)) (f (Circle.exp t)) := by linarith
    have hdiam : dist (Circle.exp s) (Circle.exp t) ≤ 2 := by
      change dist ((Circle.exp s : Circle) : ℂ) ((Circle.exp t : Circle) : ℂ) ≤ 2
      rw [Complex.dist_eq]
      have h1 : ‖(Circle.exp s : ℂ)‖ = 1 := Circle.norm_coe _
      have h2 : ‖(Circle.exp t : ℂ)‖ = 1 := Circle.norm_coe _
      linarith [norm_sub_le (Circle.exp s : ℂ) (Circle.exp t : ℂ)]
    calc min (v₀ / 2) (c₀ / 4) * dist (Circle.exp s) (Circle.exp t)
        ≤ (c₀ / 4) * dist (Circle.exp s) (Circle.exp t) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg
      _ ≤ (c₀ / 4) * 2 := mul_le_mul_of_nonneg_left hdiam (by positivity)
      _ = c₀ / 2 := by ring
      _ ≤ dist (f (Circle.exp s)) (f (Circle.exp t)) := hf_ge

end InscribedSquareR2H1

open Filter Topology Metric ContDiff Manifold InscribedSquare in
theorem OMA.solution : OMA.R_InscribedSquare_exists_inscribed_rectangle_of_smooth_R2.H1 := by
  intro γ hγ
  have hcd : ContDiff ℝ ∞ (γ ∘ Circle.exp) := InscribedSquareR2H1.contDiff_gamma_comp_exp hγ
  have hvel_cont : Continuous (deriv (γ ∘ Circle.exp)) := hcd.continuous_deriv (by simp)
  have hvel_nz : ∀ x, deriv (γ ∘ Circle.exp) x ≠ 0 := InscribedSquareR2H1.velocity_ne_zero hγ
  obtain ⟨ε₀, m₀, hε₀, hm₀, hchord⟩ := InscribedSquareR2H1.chord_bound_of_close hγ
  -- For each `n : ℕ` and coordinate `i : Fin 2`, approximate `(γ ∘ exp) · i` within `min ε₀ (1 / (n + 1)) / 2`
  have hex : ∀ (n : ℕ) (i : Fin 2), ∃ p : MvPolynomial (Fin 2) ℚ,
      (∀ t : ℝ, |InscribedSquareR2H1.evalCircle p (Circle.exp t) - (γ (Circle.exp t)).ofLp i| ≤
        min ε₀ (1 / ((n : ℝ) + 1)) / 2) ∧
      (∀ t : ℝ, |deriv (fun s => InscribedSquareR2H1.evalCircle p (Circle.exp s)) t -
        deriv (fun s => (γ (Circle.exp s)).ofLp i) t| ≤ min ε₀ (1 / ((n : ℝ) + 1)) / 2) := by
    intro n i
    have hproj : ContDiff ℝ 1 (fun s : ℝ => (γ (Circle.exp s)).ofLp i) :=
      ((EuclideanSpace.proj i).contDiff.comp hcd).of_le (by simp)
    have hper : Function.Periodic (fun s : ℝ => (γ (Circle.exp s)).ofLp i) (2 * Real.pi) :=
      fun t => congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v.ofLp i) (InscribedSquareR2H1.periodic_two_pi_comp_exp γ t)
    exact InscribedSquareR2H1.approx_real_trig_poly_of_periodic hproj hper (by positivity)
  choose P hP_val hP_der using hex
  refine ⟨P, hvel_cont, hvel_nz, ?_, ?_, ?_, ?_⟩
  · -- Differentiability of `f n ∘ Circle.exp`
    intro n
    have hcoord (i : Fin 2) : Differentiable ℝ (fun t => InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t)) :=
      InscribedSquareR2H1.differentiable_evalCircle_exp (P n i)
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiable.comp (differentiable_pi.mpr hcoord)
  · -- Uniform convergence of `f n` to `γ`
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 2, ‖InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i‖ ^ 2 ≤
        2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
      have hle (i : Fin 2) : ‖InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i‖ ^ 2 ≤
          (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
        rw [Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i), hP_val n i t]) (hP_val n i t)
      calc ∑ i : Fin 2, ‖InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin 2, (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := Finset.sum_le_sum fun i _ => hle i
        _ = 2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by simp
    have hsqrt : √(∑ i : Fin 2, ‖InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i‖ ^ 2) ≤
        min ε₀ (1 / ((n : ℝ) + 1)) := by
      calc _ ≤ √(2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2) := Real.sqrt_le_sqrt hsum
        _ ≤ √((min ε₀ (1 / ((n : ℝ) + 1))) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (min ε₀ (1 / ((n : ℝ) + 1)))])
        _ = min ε₀ (1 / ((n : ℝ) + 1)) := Real.sqrt_sq (by positivity)
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact lt_of_le_of_lt (hsqrt.trans (min_le_right _ _)) hlt
  · -- Uniform convergence of velocities
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn t
    rw [dist_comm, dist_eq_norm, EuclideanSpace.norm_eq]
    have hfd_f (i : Fin 2) :
        (deriv (fun s => WithLp.toLp 2 (fun j : Fin 2 => InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t).ofLp i =
        deriv (fun s => InscribedSquareR2H1.evalCircle (P n i) (Circle.exp s)) t := by
      have hd : DifferentiableAt ℝ (fun s => WithLp.toLp 2 (fun j : Fin 2 =>
          InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t :=
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiable.comp
          (differentiable_pi.mpr fun j => InscribedSquareR2H1.differentiable_evalCircle_exp (P n j))) t
      have hcomp := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      exact hcomp.deriv.symm
    have hfd_γ (i : Fin 2) :
        (deriv (γ ∘ Circle.exp) t).ofLp i = deriv (fun s => (γ (Circle.exp s)).ofLp i) t := by
      have hd : DifferentiableAt ℝ (γ ∘ Circle.exp) t := (hcd.differentiable (by simp)) t
      have hcomp := (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      exact hcomp.deriv.symm
    have hsum : ∑ i : Fin 2, ‖(deriv (fun s => WithLp.toLp 2 (fun j : Fin 2 =>
          InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t - deriv (γ ∘ Circle.exp) t).ofLp i‖ ^ 2 ≤
        2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
      calc _ ≤ ∑ _i : Fin 2, (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [PiLp.sub_apply, hfd_f i, hfd_γ i, Real.norm_eq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (deriv (fun s => InscribedSquareR2H1.evalCircle (P n i) (Circle.exp s)) t - deriv (fun s => (γ (Circle.exp s)).ofLp i) t), hP_der n i t]) (hP_der n i t)
        _ = 2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by simp
    have hsqrt : √(∑ i : Fin 2, ‖(deriv (fun s => WithLp.toLp 2 (fun j : Fin 2 =>
          InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t - deriv (γ ∘ Circle.exp) t).ofLp i‖ ^ 2) ≤
        min ε₀ (1 / ((n : ℝ) + 1)) := by
      calc _ ≤ √(2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2) := Real.sqrt_le_sqrt hsum
        _ ≤ √((min ε₀ (1 / ((n : ℝ) + 1))) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (min ε₀ (1 / ((n : ℝ) + 1)))])
        _ = min ε₀ (1 / ((n : ℝ) + 1)) := Real.sqrt_sq (by positivity)
    have hlt : 1 / ((n : ℝ) + 1) < ε := by
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ hε).mp hN
      nlinarith
    exact lt_of_le_of_lt (hsqrt.trans (min_le_right _ _)) hlt
  · -- Positive bi-Lipschitz chord bound for every `n`
    intro n
    refine ⟨m₀, hm₀, hchord _ ?_ ?_ ?_⟩
    · exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiable.comp
        (differentiable_pi.mpr fun j => InscribedSquareR2H1.differentiable_evalCircle_exp (P n j))
    · intro z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin 2, ‖InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i‖ ^ 2 ≤
          2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
        calc _ ≤ ∑ _i : Fin 2, (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Real.norm_eq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i), hP_val n i t]) (hP_val n i t)
          _ = 2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by simp
      calc √(∑ i : Fin 2, ‖InscribedSquareR2H1.evalCircle (P n i) (Circle.exp t) - (γ (Circle.exp t)).ofLp i‖ ^ 2)
          ≤ √(2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2) := Real.sqrt_le_sqrt hsum
        _ ≤ √((min ε₀ (1 / ((n : ℝ) + 1))) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (min ε₀ (1 / ((n : ℝ) + 1)))])
        _ = min ε₀ (1 / ((n : ℝ) + 1)) := Real.sqrt_sq (by positivity)
        _ ≤ ε₀ := min_le_left _ _
    · intro t
      rw [EuclideanSpace.norm_eq]
      have hfd_f (i : Fin 2) :
          (deriv (fun s => WithLp.toLp 2 (fun j : Fin 2 => InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t).ofLp i =
          deriv (fun s => InscribedSquareR2H1.evalCircle (P n i) (Circle.exp s)) t := by
        have hd : DifferentiableAt ℝ (fun s => WithLp.toLp 2 (fun j : Fin 2 =>
            InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t :=
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiable.comp
            (differentiable_pi.mpr fun j => InscribedSquareR2H1.differentiable_evalCircle_exp (P n j))) t
        exact ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).deriv.symm
      have hfd_γ (i : Fin 2) :
          (deriv (γ ∘ Circle.exp) t).ofLp i = deriv (fun s => (γ (Circle.exp s)).ofLp i) t := by
        exact ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t ((hcd.differentiable (by simp)) t).hasDerivAt).deriv.symm
      have hsum : ∑ i : Fin 2, ‖(deriv (fun s => WithLp.toLp 2 (fun j : Fin 2 =>
            InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t - deriv (γ ∘ Circle.exp) t).ofLp i‖ ^ 2 ≤
          2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
        calc _ ≤ ∑ _i : Fin 2, (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [PiLp.sub_apply, hfd_f i, hfd_γ i, Real.norm_eq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (deriv (fun s => InscribedSquareR2H1.evalCircle (P n i) (Circle.exp s)) t - deriv (fun s => (γ (Circle.exp s)).ofLp i) t), hP_der n i t]) (hP_der n i t)
          _ = 2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2 := by simp
      calc √(∑ i : Fin 2, ‖(deriv (fun s => WithLp.toLp 2 (fun j : Fin 2 =>
            InscribedSquareR2H1.evalCircle (P n j) (Circle.exp s))) t - deriv (γ ∘ Circle.exp) t).ofLp i‖ ^ 2)
          ≤ √(2 * (min ε₀ (1 / ((n : ℝ) + 1)) / 2) ^ 2) := Real.sqrt_le_sqrt hsum
        _ ≤ √((min ε₀ (1 / ((n : ℝ) + 1))) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (min ε₀ (1 / ((n : ℝ) + 1)))])
        _ = min ε₀ (1 / ((n : ℝ) + 1)) := Real.sqrt_sq (by positivity)
        _ ≤ ε₀ := min_le_left _ _
