import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `RiemannHypothesis.lagarias_criterion.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1`

Landau's positivity principle for the Mellin transform `M(z) = ∫_3^∞ x^(z-1) J(x) dx`
of Nicolas's tail `J(x) = ∫_x^∞ (ψ(t) - t) ((1/log t + 1/(log t)^2) / t^2) dt`.

Proof outline:
1. Case split on `IntegrableOn k (Ioi 3)`: if not integrable, then `J x = 0` for all `x ≥ 3`
   (by Bochner `integral_undef`), so `M = 0` and `F := 0` works trivially.
2. In the integrable branch:
   - Prove `riemannZeta (s : ℂ) ≠ 0` for real `s ∈ (0, 1)` via the paired Dirichlet eta series.
   - Continue `E(z) = ∫_3^∞ (ψ(t) - t) t^(z-2) dt` to an open horizontal strip `S_δ` around
     `(-∞, b]` via `LSeries_eq_mul_integral_of_nonneg`, `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`,
     and the entire function `g(s) = Function.update (fun s => (s - 1) * riemannZeta s) 1 1`.
   - Prove Fubini `z * M(z) = T(z) - 3^z * J(3)` and `T''(z) = E'(z) + E(z)` for `Re z < 0`.
   - Integrate `E_ext' + E_ext` twice on the convex strip `S_δ` to continue `T` to `S_δ`;
     dominated convergence gives `T_ext(0) = J(3)`, so `dslope` continues `M` analytically to `S_δ`.
   - Apply Landau's positivity principle (power series expansion + `iteratedDeriv` under the
     integral + `lintegral_tsum` Tonelli) to `g(x) = J(x) + x^(-b) ≥ 0` on `Ioi X` to prove
     absolute convergence of `M(z)` for all `Re z < b`, so `F := M` is analytic on `{Re z < b}`.
-/

namespace LagariasLandauH1

open Real Complex Filter MeasureTheory Set Topology
open scoped BigOperators

/- ### Helper: Measurability of `t ↦ (t : ℂ) ^ w` -/

private lemma measurable_ofReal_cpow_const (w : ℂ) : Measurable (fun t : ℝ => (t : ℂ) ^ w) := by
  have heq : (fun t : ℝ => (t : ℂ) ^ w) =
      Set.piecewise {t : ℝ | t = 0} (fun _ => if w = 0 then (1 : ℂ) else 0)
        (fun t => Complex.exp (Complex.log (t : ℂ) * w)) := by
    ext t
    by_cases ht : t = 0
    · simp [Set.piecewise, ht, Complex.cpow_def]
    · have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      simp [Set.piecewise, ht, Complex.cpow_def_of_ne_zero htc]
  rw [heq]
  exact measurable_const.piecewise (measurableSet_singleton 0)
    (Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).mul measurable_const))

/- ### Section 1: Nonvanishing of `riemannZeta` on the real interval `(0, 1)` -/

private noncomputable def etaPair (k : ℕ) (z : ℂ) : ℂ :=
  ((2 * k + 1 : ℕ) : ℂ) ^ (-z) - ((2 * k + 2 : ℕ) : ℂ) ^ (-z)

private lemma norm_etaPair_le (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ‖etaPair k z‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := by
  have h1 : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (-z)
  let f' : ℝ → ℂ := fun x => (-z) * (x : ℂ) ^ (-z - 1)
  have hderiv : ∀ x ∈ Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ), HasDerivWithinAt f (f' x) (Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le h1 hx.1
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hxpos)
    have hpow : HasDerivAt (fun w : ℂ => w ^ (-z)) ((-z) * (x : ℂ) ^ (-z - 1)) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := -z) hslit
    exact (hpow.comp_ofReal).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Icc (2 * k + 1 : ℝ) (2 * k + 2 : ℝ), ‖f' x‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le h1 hx.1
    dsimp only [f']
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    have hre : (-z - 1).re = -z.re - 1 := by simp
    rw [hre]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
    exact Real.rpow_le_rpow_of_nonpos h1 hx.1 (by linarith)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc _ _) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hsub : f (2 * k + 2 : ℝ) - f (2 * k + 1 : ℝ) = -etaPair k z := by
    dsimp only [f, etaPair]
    push_cast
    ring
  rw [hsub, norm_neg] at hmv
  have hdist : ‖(2 * (k : ℝ) + 2) - (2 * (k : ℝ) + 1)‖ = 1 := by
    rw [show (2 * (k : ℝ) + 2) - (2 * (k : ℝ) + 1) = 1 by ring, norm_one]
  rw [hdist, mul_one] at hmv
  exact hmv

private lemma summable_etaPair {z : ℂ} (hz : 0 < z.re) : Summable (fun k => etaPair k z) := by
  have hsum_rpow : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-z.re - 1)) := by
    have h := (Real.summable_nat_rpow_inv (p := z.re + 1)).mpr (by linarith)
    have hshift := h.comp_injective (Nat.succ_injective)
    refine hshift.congr fun k => ?_
    rw [Function.comp_apply, Nat.cast_succ, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ * ((k : ℝ) + 1) ^ (-z.re - 1))
    (hsum_rpow.mul_left _) fun k => ?_
  refine (norm_etaPair_le k hz).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)

private lemma differentiableOn_tsum_etaPair :
    DifferentiableOn ℂ (fun z => ∑' k : ℕ, etaPair k z) {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀
  have hz₀_re : 0 < z₀.re := hz₀
  set ε : ℝ := z₀.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hball_sub : Metric.closedBall z₀ ε ⊆ {z : ℂ | ε ≤ z.re} := by
    intro z hz
    have h1 : |z.re - z₀.re| ≤ ε := by
      calc |z.re - z₀.re| = |(z - z₀).re| := by simp
        _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
        _ = dist z z₀ := (Complex.dist_eq z z₀).symm
        _ ≤ ε := Metric.mem_closedBall.mp hz
    show ε ≤ z.re
    dsimp [ε] at h1 ⊢
    linarith [(abs_le.mp h1).1]
  have hM : ∀ k : ℕ, ∀ z ∈ Metric.closedBall z₀ ε,
      ‖etaPair k z‖ ≤ (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1) := by
    intro k z hz
    have hzre : ε ≤ z.re := hball_sub hz
    have hznorm : ‖z‖ ≤ ‖z₀‖ + ε := by
      have h1 := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le z z₀]
    calc ‖etaPair k z‖ ≤ ‖z‖ * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) := norm_etaPair_le k (lt_of_lt_of_le hε hzre)
      _ ≤ (‖z₀‖ + ε) * ((2 * k + 1 : ℝ) ^ (-z.re - 1)) :=
          mul_le_mul_of_nonneg_right hznorm (Real.rpow_nonneg (by positivity) _)
      _ ≤ (‖z₀‖ + ε) * ((2 * k + 1 : ℝ) ^ (-ε - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
      _ ≤ (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
  have hsum_u : Summable (fun k : ℕ => (‖z₀‖ + ε) * ((k : ℝ) + 1) ^ (-ε - 1)) := by
    have h := (Real.summable_nat_rpow_inv (p := ε + 1)).mpr (by linarith)
    refine (h.comp_injective Nat.succ_injective).congr (fun k => ?_) |>.mul_left _
    rw [Function.comp_apply, Nat.cast_succ, ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hdiff_k : ∀ k : ℕ, Differentiable ℂ (fun z => etaPair k z) := fun k => by
    have h1 : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (differentiable_id.neg.const_cpow (Or.inl h1)).sub (differentiable_id.neg.const_cpow (Or.inl h2))
  have hunif := tendstoUniformlyOn_tsum hsum_u hM
  have hdiff_on : DifferentiableOn ℂ (fun z => ∑' k : ℕ, etaPair k z) (Metric.ball z₀ ε) := by
    have hseq : ∀ᶠ s : Finset ℕ in atTop,
        DifferentiableOn ℂ (fun z => ∑ k ∈ s, etaPair k z) (Metric.ball z₀ ε) :=
      Filter.Eventually.of_forall fun s => (Differentiable.fun_sum fun k _ => hdiff_k k).differentiableOn
    exact (hunif.mono Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      hseq Metric.isOpen_ball
  exact (hdiff_on.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))).differentiableWithinAt

private lemma one_sub_two_cpow_mul_zeta_eq_tsum_etaPair {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    (1 - (2 : ℂ) ^ (1 - z)) * riemannZeta z = ∑' k : ℕ, etaPair k z := by
  let S : Set ℂ := {w : ℂ | 0 < w.re} \ {1}
  have hS_open : IsOpen S := (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hS_conn : IsPreconnected S := by
    have hpc : IsPathConnected S := by
      refine ⟨2, ⟨by norm_num, by norm_num⟩, ?_⟩
      intro w hw
      have hw_re : 0 < w.re := hw.1
      have hw_ne : w ≠ 1 := hw.2
      by_cases him : w.im = 0
      · have h1 : JoinedIn S 2 (2 + Complex.I) := by
          refine JoinedIn.ofLine (f := fun t : ℝ => 2 + (t : ℂ) * Complex.I) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, _, rfl⟩
            refine ⟨by simp, fun h => ?_⟩
            have hre := congrArg Complex.re h
            simp at hre
        have h2 : JoinedIn S (2 + Complex.I) (w + Complex.I) := by
          refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * (2 + Complex.I) + (t : ℂ) * (w + Complex.I)) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, ht, rfl⟩
            refine ⟨?_, fun h => ?_⟩
            · change 0 < (((1 - t : ℝ) : ℂ) * (2 + Complex.I) + (t : ℂ) * (w + Complex.I)).re
              simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, zero_mul, sub_zero, add_zero, Complex.re_ofNat]
              rcases eq_or_lt_of_le ht.1 with rfl | ht0
              · linarith
              · nlinarith [ht.2, hw_re]
            · have him' := congrArg Complex.im h
              simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_im, add_zero, zero_mul, Complex.im_ofNat, Complex.one_im, him] at him'
              linarith
        have h3 : JoinedIn S (w + Complex.I) w := by
          refine JoinedIn.ofLine (f := fun t : ℝ => w + ((1 - t : ℝ) : ℂ) * Complex.I) ?_ ?_ ?_ ?_
          · fun_prop
          · simp
          · simp
          · rintro _ ⟨t, _, rfl⟩
            refine ⟨by simp [hw_re], fun h => ?_⟩
            have hre := congrArg Complex.re h
            have hre' : w.re = (1 : ℂ).re := by simpa using hre
            exact hw_ne (Complex.ext hre' him)
        exact (h1.trans h2).trans h3
      · refine JoinedIn.ofLine (f := fun t : ℝ => ((1 - t : ℝ) : ℂ) * 2 + (t : ℂ) * w) ?_ ?_ ?_ ?_
        · fun_prop
        · simp
        · simp
        · rintro _ ⟨t, ht, rfl⟩
          refine ⟨?_, fun h => ?_⟩
          · change 0 < (((1 - t : ℝ) : ℂ) * 2 + (t : ℂ) * w).re
            simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.re_ofNat]
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · linarith
            · nlinarith [ht.2, hw_re]
          · have him' := congrArg Complex.im h
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              mul_zero, add_zero, zero_mul, zero_add, Complex.im_ofNat, Complex.one_im] at him'
            have ht0 : t = 0 := (mul_eq_zero.mp him').resolve_right him
            have hre := congrArg Complex.re h
            simp [ht0] at hre
    exact hpc.isConnected.isPreconnected
  let LHS : ℂ → ℂ := fun w => (1 - (2 : ℂ) ^ (1 - w)) * riemannZeta w
  let RHS : ℂ → ℂ := fun w => ∑' k : ℕ, etaPair k w
  have hLHS_an : AnalyticOnNhd ℂ LHS S := by
    refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hS_open
    have h1 : DifferentiableAt ℂ (fun u : ℂ => 1 - (2 : ℂ) ^ (1 - u)) w :=
      (differentiableAt_const 1).sub ((differentiableAt_const 1 |>.sub differentiableAt_id).const_cpow (Or.inl (by norm_num)))
    exact (h1.mul (differentiableAt_riemannZeta hw.2)).differentiableWithinAt
  have hRHS_an : AnalyticOnNhd ℂ RHS S :=
    (differentiableOn_tsum_etaPair.mono Set.sdiff_subset).analyticOnNhd hS_open
  have heq_gt : ∀ w : ℂ, 1 < w.re → LHS w = RHS w := by
    intro w hw
    have hzeta : riemannZeta w = ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hw]
      refine tsum_congr fun n => ?_
      rw [Complex.cpow_neg, one_div]; push_cast; rfl
    have hsum_shift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w)) := by
      have hr : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-w.re)) := by
        have h := ((Real.summable_nat_rpow_inv (p := w.re)).mpr hw).comp_injective Nat.succ_injective
        refine h.congr fun n => ?_
        rw [Function.comp_apply, ← Real.rpow_neg (by positivity)]
      refine Summable.of_norm_bounded hr fun n => ?_
      have hcast : ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re]
    have hsum_even : Summable (fun k : ℕ => ((2 * k + 2 : ℕ) : ℂ) ^ (-w)) := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp at h; omega
      exact (hsum_shift.comp_injective hinj).congr fun k => by
        simp only [Function.comp_apply]
    have hsum_odd : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-w)) := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by dsimp at h; omega
      exact (hsum_shift.comp_injective hinj).congr fun k => by
        simp only [Function.comp_apply]
    have hsplit : ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (-w) =
        (∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-w)) + ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-w) := by
      have h := tsum_even_add_odd (f := fun n : ℕ => ((n + 1 : ℕ) : ℂ) ^ (-w))
        (by simpa [Function.comp_def] using hsum_odd)
        (by
          refine hsum_even.congr fun k => ?_
          congr 1)
      rw [← h]
    have h2term : (2 : ℂ) ^ (1 - w) * riemannZeta w = 2 * ∑' k : ℕ, ((2 * k + 2 : ℕ) : ℂ) ^ (-w) := by
      rw [hzeta, ← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      have hcpow : ((2 * k + 2 : ℕ) : ℂ) ^ (-w) = (2 : ℂ) ^ (-w) * ((k + 1 : ℕ) : ℂ) ^ (-w) := by
        have hnat : ((2 * k + 2 : ℕ) : ℂ) = (((2 : ℝ) * ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; ring
        rw [hnat, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity)]
        norm_num
      rw [hcpow]
      have h21 : (2 : ℂ) ^ (1 - w) = 2 * (2 : ℂ) ^ (-w) := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
      rw [h21]; ring
    dsimp only [LHS, RHS, etaPair]
    rw [sub_mul, one_mul, h2term, hzeta, hsplit, hsum_odd.tsum_sub hsum_even]
    ring
  have hev : LHS =ᶠ[𝓝 (2 : ℂ)] RHS := by
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with w hw using heq_gt w hw
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an hS_conn ⟨by norm_num, by norm_num⟩ hev ⟨hz, hz1⟩

private lemma riemannZeta_ofReal_ne_zero_of_Ioo {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    riemannZeta (s : ℂ) ≠ 0 := by
  have h1 : (s : ℂ) ≠ 1 := by exact_mod_cast hs1.ne
  have heq := one_sub_two_cpow_mul_zeta_eq_tsum_etaPair (z := (s : ℂ)) (by simpa using hs0) h1
  intro hz
  rw [hz, mul_zero] at heq
  -- Each real term `(2k+1)^(-s) - (2k+2)^(-s)` is strictly positive
  let a : ℕ → ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ) ^ (-s) - ((2 * k + 2 : ℕ) : ℝ) ^ (-s)
  have ha_pos (k : ℕ) : 0 < a k := by
    dsimp only [a]
    have hlt : ((2 * k + 2 : ℕ) : ℝ) ^ (-s) < ((2 * k + 1 : ℕ) : ℝ) ^ (-s) :=
      Real.rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast (show 2 * k + 1 < 2 * k + 2 by omega)) (by linarith)
    linarith
  have heta_eq (k : ℕ) : etaPair k (s : ℂ) = (a k : ℂ) := by
    dsimp only [etaPair, a]
    rw [Complex.ofReal_sub, Complex.ofReal_cpow (by positivity), Complex.ofReal_cpow (by positivity)]
    simp
  have hsum_a : Summable a := by
    have hsum_c := summable_etaPair (z := (s : ℂ)) (by simpa using hs0)
    simp_rw [heta_eq] at hsum_c
    exact Complex.summable_ofReal.mp hsum_c
  have htsum_pos : 0 < ∑' k : ℕ, a k :=
    hsum_a.tsum_pos (fun k => (ha_pos k).le) 0 (ha_pos 0)
  have htsum_zero : ((∑' k : ℕ, a k : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_tsum]
    simpa [heta_eq] using heq.symm
  exact htsum_pos.ne' (Complex.ofReal_eq_zero.mp htsum_zero)

/- ### Section 2: Entire `(s - 1) * riemannZeta s` and continuation of `E(z)` -/

private noncomputable def zetaTimesSubOne : ℂ → ℂ :=
  Function.update (fun s => (s - 1) * riemannZeta s) 1 1

private lemma differentiable_zetaTimesSubOne : Differentiable ℂ zetaTimesSubOne := by
  have hdiff : DifferentiableOn ℂ zetaTimesSubOne ({1}ᶜ : Set ℂ) := by
    intro s hs
    have hs' : s ≠ 1 := Set.mem_compl_singleton_iff.mp hs
    have h1 : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) s :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hs')
    have hev : zetaTimesSubOne =ᶠ[𝓝 s] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs'] with w hw
      exact Function.update_of_ne hw _ _
    exact (h1.congr_of_eventuallyEq hev).differentiableWithinAt
  have hcont : ContinuousAt zetaTimesSubOne 1 := by
    rw [ContinuousAt, zetaTimesSubOne, Function.update_self, Metric.tendsto_nhds]
    intro ε hε
    have hres := Metric.tendsto_nhds.mp riemannZeta_residue_one ε hε
    rw [eventually_nhdsWithin_iff] at hres
    filter_upwards [hres] with s hs
    by_cases hs1 : s = 1
    · subst hs1; simp [hε]
    · rw [Function.update_of_ne hs1]
      exact hs hs1
  have h := (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (s := Set.univ) (c := 1)
    Filter.univ_mem).mp ⟨by simpa [Set.compl_eq_univ_diff] using hdiff, hcont⟩
  exact differentiableOn_univ.mp h

private lemma zetaTimesSubOne_eq {s : ℂ} (hs : s ≠ 1) :
    zetaTimesSubOne s = (s - 1) * riemannZeta s :=
  Function.update_of_ne hs _ _

private lemma zetaTimesSubOne_one : zetaTimesSubOne 1 = 1 :=
  Function.update_self _ _ _

private lemma zetaTimesSubOne_ne_zero_of_real_pos {s : ℝ} (hs : 0 < s) :
    zetaTimesSubOne (s : ℂ) ≠ 0 := by
  rcases lt_trichotomy s 1 with hlt | rfl | hgt
  · rw [zetaTimesSubOne_eq (by exact_mod_cast hlt.ne)]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hlt.ne))
      (riemannZeta_ofReal_ne_zero_of_Ioo hs hlt)
  · simp [zetaTimesSubOne_one]
  · rw [zetaTimesSubOne_eq (by exact_mod_cast hgt.ne')]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hgt.ne'))
      (riemannZeta_ne_zero_of_one_lt_re (by simpa using hgt))

private noncomputable def E_ext (z : ℂ) : ℂ :=
  -(deriv zetaTimesSubOne (1 - z)) / ((1 - z) * zetaTimesSubOne (1 - z)) - 1 / (1 - z) -
    ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)

private lemma E_ext_eq_neg_logDeriv_zeta {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1)
    (hζ : riemannZeta (1 - z) ≠ 0) :
    E_ext z = -deriv riemannZeta (1 - z) / ((1 - z) * riemannZeta (1 - z)) + 1 / z -
      ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) := by
  have hs1 : 1 - z ≠ 1 := by intro h; apply hz0; linear_combination -h
  have hs0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hgs : zetaTimesSubOne (1 - z) = (-z) * riemannZeta (1 - z) := by
    rw [zetaTimesSubOne_eq hs1]; ring
  have hderiv_g : deriv zetaTimesSubOne (1 - z) =
      riemannZeta (1 - z) + (-z) * deriv riemannZeta (1 - z) := by
    have hev : zetaTimesSubOne =ᶠ[𝓝 (1 - z)] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hs1] with w hw
      exact Function.update_of_ne hw _ _
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun w : ℂ => w - 1) 1 (1 - z) := (hasDerivAt_id (1 - z)).sub_const 1
    have h2 : HasDerivAt riemannZeta (deriv riemannZeta (1 - z)) (1 - z) :=
      (differentiableAt_riemannZeta hs1).hasDerivAt
    have h3 := h1.fun_mul h2
    rw [h3.deriv]
    ring
  dsimp only [E_ext]
  rw [hgs, hderiv_g]
  have hmul : (1 - z) * ((-z) * riemannZeta (1 - z)) ≠ 0 :=
    mul_ne_zero hs0 (mul_ne_zero (neg_ne_zero.mpr hz0) hζ)
  field_simp [hs0, hz0, hζ, hmul]
  ring

private lemma differentiable_compact_E_part :
    Differentiable ℂ (fun z : ℂ => ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) := by
  intro z₀
  let F : ℂ → ℝ → ℂ := fun z t => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
  let F' : ℂ → ℝ → ℂ := fun z t => ((Chebyshev.psi t - t : ℝ) : ℂ) * ((t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
  have hmeas (z : ℂ) : AEStronglyMeasurable (F z) (volume.restrict (Set.Ioc (1 : ℝ) 3)) := by
    have hψ : Measurable (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)
    exact (hψ.mul (measurable_ofReal_cpow_const _)).aestronglyMeasurable
  have hCψ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioc (1 : ℝ) 3, |Chebyshev.psi t - t| ≤ C := by
    refine ⟨Chebyshev.psi 3 + 3, by linarith [Chebyshev.psi_nonneg 3], fun t ht => ?_⟩
    have h1 := Chebyshev.psi_nonneg t
    have h2 := Chebyshev.psi_mono ht.2
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  obtain ⟨C, hC0, hC⟩ := hCψ
  have hbound_int : IntegrableOn (fun _ : ℝ => C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3) (Set.Ioc (1 : ℝ) 3) :=
    integrableOn_const (by simp)
  have hbound_le : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (1 : ℝ) 3)), ∀ z ∈ Metric.ball z₀ 1,
      ‖F' z t‖ ≤ C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
    have ht1 : 1 < t := ht.1
    have ht0 : 0 < t := by linarith
    have hzre : z.re - 2 ≤ |z₀.re| + 3 := by
      have h1 : |z.re - z₀.re| < 1 := by
        calc |z.re - z₀.re| = |(z - z₀).re| := by simp
          _ ≤ ‖z - z₀‖ := Complex.abs_re_le_norm _
          _ = dist z z₀ := (Complex.dist_eq z z₀).symm
          _ < 1 := Metric.mem_ball.mp hz
      linarith [(abs_lt.mp h1).2, le_abs_self z₀.re]
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have hpow_le : t ^ (z - 2).re ≤ (3 : ℝ) ^ (|z₀.re| + 3) := by
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      calc t ^ (z.re - 2) ≤ t ^ (|z₀.re| + 3) := Real.rpow_le_rpow_of_exponent_le ht1.le hzre
        _ ≤ (3 : ℝ) ^ (|z₀.re| + 3) := Real.rpow_le_rpow ht0.le ht.2 (by positivity)
    have hlog_le : Real.log t ≤ Real.log 3 := Real.log_le_log ht0 ht.2
    calc |Chebyshev.psi t - t| * (t ^ (z - 2).re * Real.log t)
        ≤ C * ((3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3) :=
          mul_le_mul (hC t ht) (mul_le_mul hpow_le hlog_le (Real.log_nonneg ht1.le) (by positivity))
            (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le)) hC0
      _ = C * (3 : ℝ) ^ (|z₀.re| + 3) * Real.log 3 := by ring
  have hint0 : IntegrableOn (F z₀) (Set.Ioc (1 : ℝ) 3) := by
    refine Integrable.mono' (integrableOn_const (C := C * (3 : ℝ) ^ (|z₀.re| + 3)) (by simp))
      (hmeas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    dsimp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hpow_le : t ^ (z₀ - 2).re ≤ (3 : ℝ) ^ (|z₀.re| + 3) := by
      have hre : (z₀ - 2).re = z₀.re - 2 := by simp
      rw [hre]
      calc t ^ (z₀.re - 2) ≤ t ^ (|z₀.re| + 3) :=
            Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [le_abs_self z₀.re])
        _ ≤ (3 : ℝ) ^ (|z₀.re| + 3) := Real.rpow_le_rpow ht0.le ht.2 (by positivity)
    exact mul_le_mul (hC t ht) hpow_le (Real.rpow_nonneg ht0.le _) hC0
  have hmeas' : AEStronglyMeasurable (F' z₀) (volume.restrict (Set.Ioc (1 : ℝ) 3)) := by
    have hψ : Measurable (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)
    have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (z₀ - 2) * Complex.log (t : ℂ)) :=
      (measurable_ofReal_cpow_const _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)
    exact (hψ.mul hpow).aestronglyMeasurable
  have hderiv_pt : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (1 : ℝ) 3)), ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun w => F w t) (F' z t) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [ht.1]).ne'
    have h1 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ (w - 2)) ((t : ℂ) ^ (z - 2) * Complex.log (t : ℂ)) z := by
      have := ((hasDerivAt_id z).sub_const 2).const_cpow (Or.inl ht0)
      simpa [mul_comm] using this
    exact h1.const_mul _
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound_le hbound_int hderiv_pt).2.differentiableAt

private lemma exists_strip_differentiableOn_E_ext {b : ℝ} (hb : b < 1) :
    ∃ δ : ℝ, 0 < δ ∧ DifferentiableOn ℂ E_ext {z : ℂ | z.re < b ∧ |z.im| < δ} := by
  have hdiff_at (z : ℂ) (hz1 : z ≠ 1) (hg : zetaTimesSubOne (1 - z) ≠ 0) :
      DifferentiableAt ℂ E_ext z := by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := (differentiableAt_const 1).sub differentiableAt_id
    have hgd : Differentiable ℂ (deriv zetaTimesSubOne) :=
      differentiable_zetaTimesSubOne.deriv
    have hnum : DifferentiableAt ℂ (fun w => -(deriv zetaTimesSubOne (1 - w))) z :=
      (hgd.differentiableAt.comp z h1).neg
    have hden : DifferentiableAt ℂ (fun w => (1 - w) * zetaTimesSubOne (1 - w)) z :=
      h1.mul (differentiable_zetaTimesSubOne.differentiableAt.comp z h1)
    have hden_ne : (1 - z) * zetaTimesSubOne (1 - z) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hz1.symm) hg
    have hterm1 := hnum.div hden hden_ne
    have hterm2 := (differentiableAt_const (1 : ℂ)).div h1 (sub_ne_zero.mpr hz1.symm)
    exact (hterm1.sub hterm2).sub (differentiable_compact_E_part z)
  have hcont : Continuous (fun z : ℂ => zetaTimesSubOne (1 - z)) :=
    differentiable_zetaTimesSubOne.continuous.comp (continuous_const.sub continuous_id)
  have hopen : IsOpen {z : ℂ | zetaTimesSubOne (1 - z) ≠ 0} :=
    isOpen_ne.preimage hcont
  let K : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Set.Icc (0 : ℝ) b
  have hsub : K ⊆ {z : ℂ | zetaTimesSubOne (1 - z) ≠ 0} := by
    rintro z ⟨x, hx, rfl⟩
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have heq : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    change zetaTimesSubOne (1 - (x : ℂ)) ≠ 0
    rw [heq]
    exact zetaTimesSubOne_ne_zero_of_real_pos h1x
  classical
  have hcomp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hball : ∀ z ∈ K, ∃ r > 0, Metric.ball z r ⊆ {w : ℂ | zetaTimesSubOne (1 - w) ≠ 0} :=
    fun z hz => Metric.isOpen_iff.mp hopen z (hsub hz)
  choose r hr_pos hr_sub using hball
  let U : ℂ → Set ℂ := fun z => if hz : z ∈ K then Metric.ball z (r z hz / 2) else ∅
  have hU_open : ∀ z ∈ K, IsOpen (U z) := fun z hz => by simp [U, hz, Metric.isOpen_ball]
  have hU_cov : K ⊆ ⋃ z ∈ K, U z := fun z hz =>
    Set.mem_biUnion hz (by simp only [U, hz, dite_true]; exact Metric.mem_ball_self (by linarith [hr_pos z hz]))
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hcomp.elim_finite_subcover_image hU_open hU_cov
  have hne : t.Nonempty ∨ b < 0 := by
    by_cases hb0 : 0 ≤ b
    · left
      have h0 : (0 : ℂ) ∈ K := ⟨0, ⟨le_rfl, hb0⟩, by simp⟩
      have hmem := ht_cov h0
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨w, hw, _⟩ := hmem
      exact ⟨w, hw⟩
    · right; linarith
  rcases hne with ht_ne | hb_neg
  · let tfin : Finset ℂ := ht_fin.toFinset
    have htfin_ne : tfin.Nonempty := by
      obtain ⟨w, hw⟩ := ht_ne
      exact ⟨w, ht_fin.mem_toFinset.mpr hw⟩
    let δ : ℝ := tfin.inf' htfin_ne (fun z => if hz : z ∈ K then r z hz / 2 else 1)
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      rw [Finset.lt_inf'_iff]
      intro z hz
      split_ifs with h
      · linarith [hr_pos z h]
      · norm_num
    refine ⟨δ, hδ_pos, fun z hz => ?_⟩
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz; linarith
    have hg : zetaTimesSubOne (1 - z) ≠ 0 := by
      by_cases hre : z.re < 0
      · have h1re : 1 < (1 - z).re := by simp; linarith
        rw [zetaTimesSubOne_eq (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
        exact mul_ne_zero (sub_ne_zero.mpr (by intro h; have := congrArg Complex.re h; simp at this; linarith))
          (riemannZeta_ne_zero_of_one_lt_re h1re)
      · have hre_mem : (z.re : ℂ) ∈ K := ⟨z.re, ⟨not_lt.mp hre, hz.1.le⟩, rfl⟩
        have hmem := ht_cov hre_mem
        rw [Set.mem_iUnion₂] at hmem
        obtain ⟨w, hwt, hball_w⟩ := hmem
        have hw_in : w ∈ K := ht_sub hwt
        simp only [U, hw_in, dite_true] at hball_w
        have hδ_le : δ ≤ r w hw_in / 2 := by
          have := Finset.inf'_le (f := fun u => if hu : u ∈ K then r u hu / 2 else 1) (ht_fin.mem_toFinset.mpr hwt)
          exact this.trans_eq (by simp [hw_in])
        have hdist_zw : dist z w < r w hw_in := by
          calc dist z w ≤ dist z (z.re : ℂ) + dist (z.re : ℂ) w := dist_triangle _ _ _
            _ = |z.im| + dist (z.re : ℂ) w := by
                congr 1
                rw [Complex.dist_eq]
                have hsub : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
                  apply Complex.ext <;> simp
                rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
            _ < δ + r w hw_in / 2 := add_lt_add hz.2 (Metric.mem_ball.mp hball_w)
            _ ≤ r w hw_in / 2 + r w hw_in / 2 := by linarith
            _ = r w hw_in := by ring
        exact hr_sub w hw_in hdist_zw
    exact (hdiff_at z hz1 hg).differentiableWithinAt
  · refine ⟨1, zero_lt_one, fun z hz => ?_⟩
    have hre : z.re < 0 := lt_trans hz.1 hb_neg
    have hz1 : z ≠ 1 := by intro h; rw [h] at hre; norm_num at hre
    have h1re : 1 < (1 - z).re := by simp; linarith
    have hg : zetaTimesSubOne (1 - z) ≠ 0 := by
      rw [zetaTimesSubOne_eq (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
      exact mul_ne_zero (sub_ne_zero.mpr (by intro h; have := congrArg Complex.re h; simp at this; linarith))
        (riemannZeta_ne_zero_of_one_lt_re h1re)
    exact (hdiff_at z hz1 hg).differentiableWithinAt

/- ### Section 3: Analytic antiderivative on a horizontal open strip `S_δ` -/

private lemma exists_primitive_on_strip {b δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z : ℂ | z.re < b ∧ |z.im| < δ})
    {x₀ : ℝ} (hx₀ : x₀ < b) :
    ∃ P : ℂ → ℂ, P (x₀ : ℂ) = 0 ∧
      ∀ z : ℂ, z.re < b → |z.im| < δ → HasDerivAt P (f z) z := by
  let S : Set ℂ := {z : ℂ | z.re < b ∧ |z.im| < δ}
  have hS_open : IsOpen S :=
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hf_at : ∀ z ∈ S, DifferentiableAt ℂ f z := fun z hz => hf.differentiableAt (hS_open.mem_nhds hz)
  have hf_cont : ContinuousOn f S := hf.continuousOn
  have hf'_cont : ContinuousOn (deriv f) S :=
    (hf.analyticOnNhd hS_open).deriv.continuousOn
  let P : ℂ → ℂ := fun z =>
    (∫ t in x₀..z.re, f (t : ℂ)) + Complex.I * (∫ s in (0 : ℝ)..z.im, f ((z.re : ℂ) + (s : ℂ) * Complex.I))
  refine ⟨P, by simp [P], fun z hzb hzim => ?_⟩
  have hzS : z ∈ S := ⟨hzb, hzim⟩
  have hA : HasDerivAt (fun x : ℝ => ∫ t in x₀..x, f (t : ℂ)) (f (z.re : ℂ)) z.re := by
    have hcont_t : ContinuousOn (fun t : ℝ => f (t : ℂ)) (Set.Iio b) :=
      hf_cont.comp Complex.continuous_ofReal.continuousOn (fun t ht => ⟨by simpa using ht, by simpa using hδ⟩)
    have hmem : Set.Iio b ∈ 𝓝 z.re := isOpen_Iio.mem_nhds hzb
    have hint : IntervalIntegrable (fun t : ℝ => f (t : ℂ)) volume x₀ z.re := by
      refine (hcont_t.mono ?_).intervalIntegrable
      intro t ht
      rw [Set.mem_Iio]
      have hmax : t ≤ max x₀ z.re := (Set.mem_uIcc.mp ht).elim (fun h => h.2.trans (le_max_right _ _))
        (fun h => h.2.trans (le_max_left _ _))
      exact lt_of_le_of_lt hmax (max_lt hx₀ hzb)
    have hsm : StronglyMeasurableAtFilter (fun t : ℝ => f (t : ℂ)) (𝓝 z.re) volume :=
      hcont_t.stronglyMeasurableAtFilter isOpen_Iio z.re hzb
    exact intervalIntegral.integral_hasDerivAt_right hint hsm (hcont_t.continuousAt hmem)
  have hB : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..z.im, f ((x : ℂ) + (s : ℂ) * Complex.I))
      (∫ s in (0 : ℝ)..z.im, deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I)) z.re := by
    set ε : ℝ := (b - z.re) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hbox_sub : ∀ x ∈ Metric.closedBall z.re ε, ∀ s ∈ Set.uIcc (0 : ℝ) z.im,
        ((x : ℂ) + (s : ℂ) * Complex.I) ∈ S := by
      intro x hx s hs
      have hxre : x < b := by
        have h1 : |x - z.re| ≤ ε := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp hx
        dsimp [ε] at h1
        linarith [(abs_le.mp h1).2]
      have hsim : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      refine ⟨by simpa using hxre, by simpa using hsim⟩
    have hcomp_box : IsCompact (Metric.closedBall z.re ε ×ˢ Set.uIcc (0 : ℝ) z.im) :=
      (isCompact_closedBall _ _).prod isCompact_uIcc
    have hcont_d : ContinuousOn (fun p : ℝ × ℝ => ‖deriv f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖)
        (Metric.closedBall z.re ε ×ˢ Set.uIcc (0 : ℝ) z.im) := by
      refine continuous_norm.comp_continuousOn ?_
      refine hf'_cont.comp (by fun_prop) fun p hp => hbox_sub p.1 hp.1 p.2 hp.2
    obtain ⟨M, hM⟩ := hcomp_box.exists_bound_of_continuousOn hcont_d
    have hmeas_x : ∀ᶠ (x : ℝ) in 𝓝 z.re, AEStronglyMeasurable (fun s : ℝ => f ((x : ℂ) + (s : ℂ) * Complex.I))
        (volume.restrict (Set.uIoc 0 z.im)) := by
      filter_upwards [Metric.ball_mem_nhds z.re hε] with x hx
      have hc : ContinuousOn (fun s : ℝ => f ((x : ℂ) + (s : ℂ) * Complex.I)) (Set.uIcc 0 z.im) :=
        hf_cont.comp (by fun_prop) fun s hs => hbox_sub x (Metric.ball_subset_closedBall hx) s hs
      exact (hc.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have hint_z : IntervalIntegrable (fun s : ℝ => f ((z.re : ℂ) + (s : ℂ) * Complex.I)) volume 0 z.im :=
      (hf_cont.comp (by fun_prop) fun s hs => hbox_sub z.re (Metric.mem_closedBall_self hε.le) s hs).intervalIntegrable
    have hmeas_d : AEStronglyMeasurable (fun s : ℝ => deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I))
        (volume.restrict (Set.uIoc 0 z.im)) :=
      ((hf'_cont.comp (by fun_prop) fun s hs => hbox_sub z.re (Metric.mem_closedBall_self hε.le) s hs).mono
        Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    have hbound : ∀ᵐ (s : ℝ) ∂volume, s ∈ Set.uIoc 0 z.im → ∀ x ∈ Metric.ball z.re ε,
        ‖deriv f ((x : ℂ) + (s : ℂ) * Complex.I)‖ ≤ M := by
      refine Filter.Eventually.of_forall fun s hs x hx => ?_
      have h1 := hM (x, s) ⟨Metric.ball_subset_closedBall hx, Set.uIoc_subset_uIcc hs⟩
      simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h1
    have hderiv_s : ∀ᵐ (s : ℝ) ∂volume, s ∈ Set.uIoc 0 z.im → ∀ x ∈ Metric.ball z.re ε,
        HasDerivAt (fun u : ℝ => f ((u : ℂ) + (s : ℂ) * Complex.I))
          (deriv f ((x : ℂ) + (s : ℂ) * Complex.I)) x := by
      refine Filter.Eventually.of_forall fun s hs x hx => ?_
      have hxs : ((x : ℂ) + (s : ℂ) * Complex.I) ∈ S :=
        hbox_sub x (Metric.ball_subset_closedBall hx) s (Set.uIoc_subset_uIcc hs)
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) + (s : ℂ) * Complex.I) 1 x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((s : ℂ) * Complex.I)
      have h2 := ((hf_at _ hxs).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x h1
      simpa [Function.comp_def] using h2
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds z.re hε) hmeas_x hint_z hmeas_d hbound intervalIntegrable_const hderiv_s).2
  have hFTC : Complex.I * (∫ s in (0 : ℝ)..z.im, deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I)) =
      f z - f (z.re : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    have hder : ∀ s ∈ Set.uIcc (0 : ℝ) z.im,
        HasDerivAt (fun u : ℝ => f ((z.re : ℂ) + (u : ℂ) * Complex.I))
          (Complex.I * deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I)) s := by
      intro s hs
      have hsim : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      have hzs : ((z.re : ℂ) + (s : ℂ) * Complex.I) ∈ S := ⟨by simpa using hzb, by simpa using hsim⟩
      have h1 : HasDerivAt (fun u : ℝ => (z.re : ℂ) + (u : ℂ) * Complex.I) Complex.I s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).const_add (z.re : ℂ)
      have h2 := ((hf_at _ hzs).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h1
      simpa [Function.comp_def, mul_comm] using h2
    have hint_d : IntervalIntegrable (fun s : ℝ => Complex.I * deriv f ((z.re : ℂ) + (s : ℂ) * Complex.I))
        volume 0 z.im := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (hf'_cont.comp (by fun_prop) fun s hs => ?_)
      have hsim : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      exact ⟨by simpa using hzb, by simpa using hsim⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_d]
    have hreim : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    simp [hreim]
  rw [hasDerivAt_iff_isLittleO]
  have hB' : HasDerivAt (fun x : ℝ => P ((x : ℂ) + (z.im : ℂ) * Complex.I)) (f z) z.re := by
    have h1 := hA.fun_add (hB.const_mul Complex.I)
    have hfun : (fun x : ℝ => P ((x : ℂ) + (z.im : ℂ) * Complex.I)) =
        fun x : ℝ => (∫ t in x₀..x, f (t : ℂ)) + Complex.I * (∫ s in (0 : ℝ)..z.im, f ((x : ℂ) + (s : ℂ) * Complex.I)) := by
      ext x; simp [P]
    rw [hfun]
    exact h1.congr_deriv (by rw [hFTC]; ring)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hf_cont_z : ContinuousAt f z := (hf_at z hzS).continuousAt
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hf_cont_z (c / 2) (by linarith)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hS_open z hzS
  have hB_lo := Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hB') (by linarith : 0 < c / 2)
  obtain ⟨r₃, hr₃_pos, hr₃⟩ := Metric.eventually_nhds_iff.mp hB_lo
  set r : ℝ := min r₁ (min r₂ r₃)
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min hr₂_pos hr₃_pos)
  filter_upwards [Metric.ball_mem_nhds z hr_pos] with w hw
  have hdist_wz : ‖w - z‖ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
  have hdx : |w.re - z.re| ≤ ‖w - z‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
  have hdy : |w.im - z.im| ≤ ‖w - z‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  let m : ℂ := (w.re : ℂ) + (z.im : ℂ) * Complex.I
  have hvert : ‖P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z‖ ≤ (c / 2) * |w.im - z.im| := by
    have hhint (s : ℝ) (hs : s ∈ Set.uIcc z.im w.im) : ((w.re : ℂ) + (s : ℂ) * Complex.I) ∈ Metric.ball z r := by
      rw [Metric.mem_ball, Complex.dist_eq]
      have h2 : |s - z.im| ≤ |w.im - z.im| := by
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have h3 : ‖((w.re : ℂ) + (s : ℂ) * Complex.I) - z‖ ≤ ‖w - z‖ := by
        rw [Complex.norm_def, Complex.norm_def]
        refine Real.sqrt_le_sqrt ?_
        simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, add_zero, mul_one, zero_add]
        have hsq : (s - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := sq_le_sq.mpr h2
        nlinarith
      exact lt_of_le_of_lt h3 hdist_wz
    have hint1 : IntervalIntegrable (fun s : ℝ => f ((w.re : ℂ) + (s : ℂ) * Complex.I)) volume 0 z.im := by
      refine ContinuousOn.intervalIntegrable (hf_cont.comp (by fun_prop) fun s hs => ?_)
      have hw_r2 : w ∈ Metric.ball z r₂ := by
        rw [Metric.mem_ball, Complex.dist_eq]
        exact lt_of_lt_of_le hdist_wz (min_le_right _ _ |>.trans (min_le_left _ _))
      have hre_w : w.re < b := (hr₂ hw_r2).1
      have hsim : |s| < δ := by
        have h1 : |s| ≤ |z.im| := by
          rcases Set.mem_uIcc.mp hs with ⟨h0, h2⟩ | ⟨h2, h0⟩
          · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h2)]; exact h2
          · rw [abs_of_nonpos h0, abs_of_nonpos (h2.trans h0)]; linarith
        exact lt_of_le_of_lt h1 hzim
      exact ⟨by simpa using hre_w, by simpa using hsim⟩
    have hint2 : IntervalIntegrable (fun s : ℝ => f ((w.re : ℂ) + (s : ℂ) * Complex.I)) volume z.im w.im :=
      ContinuousOn.intervalIntegrable (hf_cont.comp (by fun_prop) fun s hs =>
        hr₂ (lt_of_lt_of_le (Metric.mem_ball.mp (hhint s hs)) (min_le_right _ _ |>.trans (min_le_left _ _))))
    have hdiff_P : P w - P m = Complex.I * (∫ s in z.im..w.im, f ((w.re : ℂ) + (s : ℂ) * Complex.I)) := by
      have hm_re : m.re = w.re := by simp [m]
      have hm_im : m.im = z.im := by simp [m]
      dsimp only [P]
      rw [hm_re, hm_im, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      ring
    have hconst_int : ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z =
        Complex.I * (∫ _s in z.im..w.im, f z) := by
      rw [intervalIntegral.integral_const, Complex.real_smul]; ring
    rw [hdiff_P, hconst_int, ← mul_sub, ← intervalIntegral.integral_sub hint2 intervalIntegrable_const,
      norm_mul, Complex.norm_I, one_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (C := c / 2) fun s hs => ?_
    have hmem := hhint s (Set.uIoc_subset_uIcc hs)
    have hlt : dist ((w.re : ℂ) + (s : ℂ) * Complex.I) z < r₁ :=
      lt_of_lt_of_le (Metric.mem_ball.mp hmem) (min_le_left _ _)
    exact (by simpa [Complex.dist_eq] using hr₁ hlt : ‖f ((w.re : ℂ) + (s : ℂ) * Complex.I) - f z‖ < c / 2).le
  have hhoriz : ‖P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z‖ ≤ (c / 2) * |w.re - z.re| := by
    have hdist_r3 : dist w.re z.re < r₃ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt hdx (lt_of_lt_of_le hdist_wz (min_le_right _ _ |>.trans (min_le_right _ _)))
    have h1 := hr₃ hdist_r3
    have hreim : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    simpa [m, hreim, Real.norm_eq_abs, Complex.real_smul] using h1
  have hsplit : P w - P z - (w - z) • f z =
      (P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z) +
      (P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z) := by
    rw [smul_eq_mul]
    have hwz : w - z = ((w.re - z.re : ℝ) : ℂ) + ((w.im - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hwz]; ring
  rw [hsplit]
  calc ‖(P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z) +
        (P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z)‖
      ≤ ‖P w - P m - ((w.im - z.im : ℝ) : ℂ) * Complex.I * f z‖ +
        ‖P m - P z - ((w.re - z.re : ℝ) : ℂ) * f z‖ := norm_add_le _ _
    _ ≤ (c / 2) * |w.im - z.im| + (c / 2) * |w.re - z.re| := add_le_add hvert hhoriz
    _ ≤ (c / 2) * ‖w - z‖ + (c / 2) * ‖w - z‖ := by
        nlinarith [hdx, hdy]
    _ = c * ‖w - z‖ := by ring

/- ### Section 4: Identities for `J`, `M`, `T`, `E` on `{z | z.re < 0}` -/

private noncomputable def nicolasK (t : ℝ) : ℝ :=
  (Chebyshev.psi t - t) * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)

private noncomputable def nicolasJ (x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, nicolasK t

private noncomputable def nicolasM (z : ℂ) : ℂ :=
  ∫ x in Set.Ioi (3 : ℝ), (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)

private noncomputable def nicolasT (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (nicolasK t : ℂ)

private noncomputable def nicolasE (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (3 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)

private lemma nicolasK_integrableOn_Ioc {x : ℝ} (hx : 3 ≤ x) :
    IntegrableOn nicolasK (Set.Ioc (3 : ℝ) x) := by
  have hψ : IntervalIntegrable (fun t : ℝ => Chebyshev.psi t - t) volume 3 x :=
    (Chebyshev.psi_mono.intervalIntegrable).sub (continuous_id.intervalIntegrable _ _)
  have hw_cont : ContinuousOn (fun t : ℝ => (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2) (Set.uIcc 3 x) := by
    intro t ht
    have ht3 : 3 ≤ t := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h1 : ContinuousAt (fun u : ℝ => (1 / Real.log u + 1 / (Real.log u) ^ 2) / u ^ 2) t := by
      have hlog : ContinuousAt Real.log t := Real.continuousAt_log ht0
      exact (((continuousAt_const.div hlog hlog0).add
        (continuousAt_const.div (hlog.pow 2) (pow_ne_zero 2 hlog0))).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 ht0))
    exact h1.continuousWithinAt
  have hmul := hψ.mul_continuousOn hw_cont
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hmul

private lemma nicolasJ_eq_zero_of_not_integrable (hnot : ¬ IntegrableOn nicolasK (Set.Ioi (3 : ℝ)))
    {x : ℝ} (hx : 3 ≤ x) : nicolasJ x = 0 := by
  have hnot_x : ¬ IntegrableOn nicolasK (Set.Ioi x) := by
    intro hint_x
    apply hnot
    have hunion : Set.Ioc (3 : ℝ) x ∪ Set.Ioi x = Set.Ioi (3 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hx
    rw [← hunion]
    exact (nicolasK_integrableOn_Ioc hx).union hint_x
  exact MeasureTheory.integral_undef hnot_x

private lemma psi_sub_self_le (t : ℝ) (ht : 1 ≤ t) :
    |Chebyshev.psi t - t| ≤ (Real.log 4 + 5) * t := by
  have h1 := Chebyshev.psi_nonneg t
  have h2 := Chebyshev.psi_le_const_mul_self (by linarith : 0 ≤ t)
  rw [abs_le]
  constructor
  · linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  · linarith

private lemma log_pow_le_rpow (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → (Real.log t) ^ n ≤ C * t ^ α := by
  refine ⟨(n.factorial : ℝ) / α ^ n, by positivity, fun t ht => ?_⟩
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 : (α * Real.log t) ^ n / (n.factorial : ℝ) ≤ Real.exp (α * Real.log t) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have hexp : Real.exp (α * Real.log t) = t ^ α := by
    rw [mul_comm, Real.rpow_def_of_pos (by linarith)]
  rw [hexp, mul_pow, div_le_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

private lemma integral_ofReal_eq (f : ℝ → ℝ) (μ : Measure ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal (𝕜 := ℂ)

private lemma measurable_nicolasK : Measurable nicolasK := by
  have h1 : Measurable (fun t : ℝ => Chebyshev.psi t - t) :=
    Chebyshev.psi_mono.measurable.sub measurable_id
  have hlog : Measurable (fun t : ℝ => Real.log t) := Real.measurable_log
  have hlog2 : Measurable (fun t : ℝ => (Real.log t) ^ 2) := hlog.pow_const 2
  have hnum : Measurable (fun t : ℝ => 1 / Real.log t + 1 / (Real.log t) ^ 2) :=
    (measurable_const.div hlog).add (measurable_const.div hlog2)
  have hden : Measurable (fun t : ℝ => t ^ 2) := (continuous_pow 2 : Continuous (fun t : ℝ => t ^ 2)).measurable
  exact h1.mul (hnum.div hden)

private lemma integrableOn_log_pow_mul_rpow (n : ℕ) {σ : ℝ} (hσ : σ < 0) {a : ℝ} (ha : 1 < a) :
    IntegrableOn (fun t : ℝ => (Real.log t) ^ n * t ^ (σ - 1)) (Set.Ioi a) := by
  obtain ⟨C, hC, hlog⟩ := log_pow_le_rpow n (α := -σ / 2) (by linarith)
  have hint_rpow : IntegrableOn (fun t : ℝ => C * t ^ (σ / 2 - 1)) (Set.Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : σ / 2 - 1 < -1) (by linarith : 0 < a)).const_mul C
  refine hint_rpow.mono' ?_ ?_
  · have h0 : Measurable (fun t : ℝ => (Real.log t) ^ n) := Real.measurable_log.pow_const n
    have h1 : Measurable (fun t : ℝ => t ^ (σ - 1)) := measurable_id.pow_const (σ - 1)
    exact (h0.mul h1).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := (ha.trans ht).le
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg ht1) n) (Real.rpow_nonneg ht0.le _))]
    calc (Real.log t) ^ n * t ^ (σ - 1)
        ≤ (C * t ^ (-σ / 2)) * t ^ (σ - 1) :=
          mul_le_mul_of_nonneg_right (hlog t ht1) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ (-σ / 2) * t ^ (σ - 1)) := by ring
      _ = C * t ^ (σ / 2 - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

private lemma nicolasE_eq_E_ext {z : ℂ} (hz : z.re < 0) : nicolasE z = E_ext z := by
  let s : ℂ := 1 - z
  have hs_re : 1 < s.re := by simp [s]; linarith
  have hs_ne0 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hs_ne1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this; linarith
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have hz1 : z ≠ 1 := by intro h; rw [h] at hz; norm_num at hz
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.log 4 + 4, Filter.eventually_ge_atTop 1 |>.mono fun n hn => ?_⟩
    have hsum : ∑ k ∈ Finset.Icc 1 n, ArithmeticFunction.vonMangoldt k = Chebyshev.psi (n : ℝ) := by
      rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun k hk hnot => ?_
      have hk0 : k = 0 := by simp only [Finset.mem_Icc] at hk hnot; omega
      simp [hk0]
    rw [hsum, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Chebyshev.psi_nonneg _), abs_of_nonneg (Nat.cast_nonneg n)]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hL := LSeries_eq_mul_integral_of_nonneg (f := fun n => ArithmeticFunction.vonMangoldt n)
    (r := 1) zero_le_one hs_re hO (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  have hL_zeta : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -deriv riemannZeta s / riemannZeta s := by
    simpa using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs_re
  have hψ_int : ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) =
      -deriv riemannZeta s / (s * riemannZeta s) := by
    have heq_int : (∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ)) *
        (t : ℂ) ^ (-(s + 1))) = ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have hsum : ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt k = Chebyshev.psi t := by
        rw [Chebyshev.psi_eq_sum_Icc]
        refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn hnot => ?_
        have hn0 : n = 0 := by simp only [Finset.mem_Icc] at hn hnot; omega
        simp [hn0]
      rw [← Complex.ofReal_sum, hsum, show -(s + 1) = z - 2 by dsimp [s]; ring]
    rw [heq_int] at hL
    have hL' : -deriv riemannZeta s / riemannZeta s =
        s * ∫ t in Set.Ioi (1 : ℝ), (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) := by
      simpa [hL_zeta] using hL
    have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs_re
    rw [eq_div_iff (mul_ne_zero hs_ne0 hζ)]
    have h1 := congrArg (fun w => w * riemannZeta s) hL'
    rw [div_mul_cancel₀ _ hζ] at h1
    linear_combination -h1
  have ht_int : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) * (t : ℂ) ^ (z - 2) = -(1 / z) := by
    have heq : EqOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Set.Ioi (1 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : (t : ℂ) * (t : ℂ) ^ (z - 2) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (z - 2) := by
        rw [Complex.cpow_one]
      rw [h1, ← Complex.cpow_add _ _ ht0]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have h1 := integral_Ioi_cpow_of_lt (a := z - 1) (c := (1 : ℝ)) (by simp; linarith) zero_lt_one
    simpa [sub_add_cancel, neg_div, one_div] using h1
  -- 3. Combine on `Ioi 1` and split `Ioi 1 = Ioc 1 3 ∪ Ioi 3`
  have hint_ψ : IntegrableOn (fun t : ℝ => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) zero_lt_one).const_mul (Real.log 4 + 4)).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp Chebyshev.psi_mono.measurable).mul
        (measurable_ofReal_cpow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Chebyshev.psi_nonneg t),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      calc Chebyshev.psi t * t ^ (z.re - 2)
          ≤ ((Real.log 4 + 4) * t) * t ^ (z.re - 2) :=
            mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self ht0.le) (Real.rpow_nonneg ht0.le _)
        _ = (Real.log 4 + 4) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
        _ = (Real.log 4 + 4) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hint_t : IntegrableOn (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) zero_lt_one).mono' ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.mul
        (measurable_ofReal_cpow_const _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      have hre : (z - 2).re = z.re - 2 := by simp
      rw [hre]
      exact le_of_eq (by rw [← Real.rpow_one_add' ht0.le (by linarith : (1 : ℝ) + (z.re - 2) ≠ 0)]; congr 1; ring)
  have hint_diff : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (1 : ℝ)) := by
    have heq : (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
        (fun t : ℝ => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2)) - (fun t : ℝ => (t : ℂ) * (t : ℂ) ^ (z - 2)) := by
      ext t; simp [Pi.sub_apply, sub_mul]
    rw [heq]
    exact hint_ψ.sub hint_t
  have hsplit : (∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
      (∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) +
      nicolasE z := by
    have hu : Set.Ioc (1 : ℝ) 3 ∪ Set.Ioi (3 : ℝ) = Set.Ioi (1 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi (by norm_num)
    have hdisj : Disjoint (Set.Ioc (1 : ℝ) 3) (Set.Ioi (3 : ℝ)) := Set.Ioc_disjoint_Ioi_same
    rw [← hu, setIntegral_union hdisj measurableSet_Ioi
      (hint_diff.mono_set (Set.Ioc_subset_Ioi_self)) (hint_diff.mono_set (Set.Ioi_subset_Ioi (by norm_num)))]
    rfl
  have hfull : ∫ t in Set.Ioi (1 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) =
      -deriv riemannZeta s / (s * riemannZeta s) + 1 / z := by
    have heq : (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) =
        fun t => (Chebyshev.psi t : ℂ) * (t : ℂ) ^ (z - 2) - (t : ℂ) * (t : ℂ) ^ (z - 2) := by
      ext t; push_cast; ring
    rw [heq, integral_sub hint_ψ hint_t, hψ_int, ht_int]; ring
  rw [E_ext_eq_neg_logDeriv_zeta hz0 hz1 (riemannZeta_ne_zero_of_one_lt_re hs_re)]
  change nicolasE z = -deriv riemannZeta s / (s * riemannZeta s) + 1 / z -
    ∫ t in Set.Ioc (1 : ℝ) 3, ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)
  linear_combination hfull - hsplit

private lemma hasDerivAt_nicolasE {z : ℂ} (hz : z.re < 0) :
    HasDerivAt nicolasE (∫ t in Set.Ioi (3 : ℝ), ((Chebyshev.psi t - t : ℝ) : ℂ) *
      (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ)) z := by
  set ε : ℝ := -z.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hmeas (w : ℂ) : AEStronglyMeasurable
      (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2)) (volume.restrict (Set.Ioi (3 : ℝ))) :=
    ((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
      (measurable_ofReal_cpow_const _)).aestronglyMeasurable
  have hint0 : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul
      (Real.log 4 + 5)).mono' (hmeas z) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (z - 2).re = z.re - 2 := by simp
    rw [hre]
    calc |Chebyshev.psi t - t| * t ^ (z.re - 2)
        ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) :=
          mul_le_mul_of_nonneg_right (psi_sub_self_le t (by linarith [Set.mem_Ioi.mp ht])) (Real.rpow_nonneg ht0.le _)
      _ = (Real.log 4 + 5) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 5) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
      (volume.restrict (Set.Ioi (3 : ℝ))) :=
    (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
      (measurable_ofReal_cpow_const _)).mul
      (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).aestronglyMeasurable
  have hbound_int : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) := by
    have h1 : IntegrableOn (fun t : ℝ => (Real.log 4 + 5) * (Real.log t ^ 1 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
      (integrableOn_log_pow_mul_rpow 1 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul (Real.log 4 + 5)
    simpa only [pow_one] using h1
  have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
      ‖((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)‖ ≤
      (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
    have ht0 : 0 < t := by linarith
    have hwre : w.re ≤ -ε := by
      have h1 : |w.re - z.re| < ε := by
        calc |w.re - z.re| = |(w - z).re| := by simp
          _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
          _ = dist w z := (Complex.dist_eq w z).symm
          _ < ε := Metric.mem_ball.mp hw
      dsimp [ε] at h1 ⊢
      linarith [(abs_lt.mp h1).2]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
    have hre : (w - 2).re = w.re - 2 := by simp
    rw [hre]
    calc |Chebyshev.psi t - t| * t ^ (w.re - 2) * Real.log t
        ≤ ((Real.log 4 + 5) * t) * t ^ (-ε - 2) * Real.log t := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg ht1.le)
          exact mul_le_mul (psi_sub_self_le t ht1.le)
            (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
            (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = (Real.log 4 + 5) * (Real.log t * (t ^ (1 : ℝ) * t ^ (-ε - 2))) := by rw [Real.rpow_one]; ring
      _ = (Real.log 4 + 5) * (Real.log t * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3; ring
  have hderiv_pt : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
      HasDerivAt (fun u : ℂ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (u - 2))
        (((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
    have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ (u - 2)) ((t : ℂ) ^ (w - 2) * Complex.log (t : ℂ)) w := by
      have := ((hasDerivAt_id w).sub_const 2).const_cpow (Or.inl ht0)
      simpa [mul_comm] using this
    simpa [mul_assoc] using h1.const_mul (((Chebyshev.psi t - t : ℝ) : ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
    (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound hbound_int hderiv_pt).2

private lemma hasDerivAt_nicolasT_and_second {z : ℂ} (hz : z.re < 0) :
    HasDerivAt nicolasT (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) z ∧
    HasDerivAt (fun w => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
      (deriv nicolasE z + nicolasE z) z := by
  set ε : ℝ := -z.re / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hk_bound (t : ℝ) (ht : 3 < t) : |nicolasK t| ≤ (Real.log 4 + 5) * (2 / (Real.log 3 * t)) := by
    have ht0 : 0 < t := by linarith
    have hlog3 : 1 < Real.log 3 := by
      have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) this
    have hlogt : Real.log 3 < Real.log t := Real.log_lt_log (by norm_num) ht
    have hlogt1 : 1 < Real.log t := hlog3.trans hlogt
    have hw_pos : 0 ≤ (1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2 := by positivity
    dsimp only [nicolasK]
    rw [abs_mul, abs_of_nonneg hw_pos]
    have hinv : 1 / Real.log t + 1 / (Real.log t) ^ 2 ≤ 2 / Real.log 3 := by
      have h1 : 1 / Real.log t ≤ 1 / Real.log 3 := one_div_le_one_div_of_le (by linarith) hlogt.le
      have h2 : 1 / (Real.log t) ^ 2 ≤ 1 / Real.log 3 := by
        refine one_div_le_one_div_of_le (by linarith) ?_
        nlinarith
      have h3 : 1 / Real.log 3 + 1 / Real.log 3 = 2 / Real.log 3 := by ring
      linarith
    calc |Chebyshev.psi t - t| * ((1 / Real.log t + 1 / (Real.log t) ^ 2) / t ^ 2)
        ≤ ((Real.log 4 + 5) * t) * ((2 / Real.log 3) / t ^ 2) :=
          mul_le_mul (psi_sub_self_le t (by linarith))
            (div_le_div_of_nonneg_right hinv (sq_nonneg t)) hw_pos (by positivity)
      _ = (Real.log 4 + 5) * (2 / (Real.log 3 * t)) := by field_simp [ht0.ne']
  have hk_meas : Measurable nicolasK := measurable_nicolasK
  -- First derivative of `nicolasT`
  have hT1 : HasDerivAt nicolasT
      (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) z := by
    have hmeas (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      ((measurable_ofReal_cpow_const _).mul
        (Complex.continuous_ofReal.measurable.comp hk_meas)).aestronglyMeasurable
    let hC : ℝ := (Real.log 4 + 5) * (2 / Real.log 3)
    have hint0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul hC).mono'
        (hmeas z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
      calc t ^ z.re * |nicolasK t|
          ≤ t ^ z.re * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) :=
            mul_le_mul_of_nonneg_left (hk_bound t ht) (Real.rpow_nonneg ht0.le _)
        _ = hC * (t ^ z.re * t ^ (-1 : ℝ)) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2
    have hmeas' : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((measurable_ofReal_cpow_const _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
        (Complex.continuous_ofReal.measurable.comp hk_meas)).aestronglyMeasurable
    have hbound_int : IntegrableOn (fun t : ℝ => hC * (Real.log t * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) := by
      have h1 : IntegrableOn (fun t : ℝ => hC * (Real.log t ^ 1 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
        (integrableOn_log_pow_mul_rpow 1 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul hC
      simpa only [pow_one] using h1
    have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        ‖(t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ)‖ ≤ hC * (Real.log t * t ^ (-ε - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      have hwre : w.re ≤ -ε := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        dsimp [ε] at h1 ⊢
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ w.re * Real.log t * |nicolasK t|
          ≤ t ^ (-ε) * Real.log t * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) := by
            refine mul_le_mul ?_ (hk_bound t ht) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le))
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1.le hwre) (Real.log_nonneg ht1.le)
        _ = hC * (Real.log t * (t ^ (-ε) * t ^ (-1 : ℝ))) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have hderiv_pt : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (t : ℂ) ^ u * (nicolasK t : ℂ))
          ((t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ u) ((t : ℂ) ^ w * Complex.log (t : ℂ)) w := by
        simpa [mul_comm] using (hasDerivAt_id w).const_cpow (Or.inl ht0)
      exact h1.mul_const _
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound hbound_int hderiv_pt).2
  -- Second derivative of `nicolasT`
  have hT2 : HasDerivAt (fun w => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
      (∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)) z := by
    let hC : ℝ := (Real.log 4 + 5) * (2 / Real.log 3)
    have hmeas (w : ℂ) : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ w * Complex.log (t : ℂ) * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((measurable_ofReal_cpow_const _).mul
        (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
        (Complex.continuous_ofReal.measurable.comp hk_meas)).aestronglyMeasurable
    have hint0 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * Complex.log (t : ℂ) * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_log_pow_mul_rpow 1 (σ := z.re) hz (a := 3) (by norm_num)).const_mul hC).mono'
        (hmeas z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ z.re * Real.log t * |nicolasK t|
          ≤ t ^ z.re * Real.log t * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) :=
            mul_le_mul_of_nonneg_left (hk_bound t ht) (mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.log_nonneg ht1.le))
        _ = hC * (Real.log t ^ 1 * (t ^ z.re * t ^ (-1 : ℝ))) := by
            rw [pow_one, Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t ^ 1 * t ^ (z.re - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have hmeas' : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ))
        (volume.restrict (Set.Ioi (3 : ℝ))) :=
      (((measurable_ofReal_cpow_const _).mul
        ((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).pow_const 2)).mul
        (Complex.continuous_ofReal.measurable.comp hk_meas)).aestronglyMeasurable
    have hbound_int : IntegrableOn (fun t : ℝ => hC * (Real.log t ^ 2 * t ^ (-ε - 1))) (Set.Ioi (3 : ℝ)) :=
      (integrableOn_log_pow_mul_rpow 2 (σ := -ε) (by linarith) (a := 3) (by norm_num)).const_mul hC
    have hbound : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        ‖(t : ℂ) ^ w * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)‖ ≤ hC * (Real.log t ^ 2 * t ^ (-ε - 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0 : 0 < t := by linarith
      have hwre : w.re ≤ -ε := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        dsimp [ε] at h1 ⊢
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht1.le)]
      calc t ^ w.re * Real.log t ^ 2 * |nicolasK t|
          ≤ t ^ (-ε) * Real.log t ^ 2 * ((Real.log 4 + 5) * (2 / (Real.log 3 * t))) := by
            refine mul_le_mul ?_ (hk_bound t ht) (abs_nonneg _)
              (mul_nonneg (Real.rpow_nonneg ht0.le _) (sq_nonneg _))
            exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1.le hwre) (sq_nonneg _)
        _ = hC * (Real.log t ^ 2 * (t ^ (-ε) * t ^ (-1 : ℝ))) := by
            rw [Real.rpow_neg_one]; dsimp [hC]; field_simp [ht0.ne']
        _ = hC * (Real.log t ^ 2 * t ^ (-ε - 1)) := by rw [← Real.rpow_add ht0]; congr 3
    have hderiv_pt : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (t : ℂ) ^ u * Complex.log (t : ℂ) * (nicolasK t : ℂ))
          ((t : ℂ) ^ w * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < t by linarith [Set.mem_Ioi.mp ht]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (t : ℂ) ^ u) ((t : ℂ) ^ w * Complex.log (t : ℂ)) w := by
        simpa [mul_comm] using (hasDerivAt_id w).const_cpow (Or.inl ht0)
      have h2 := (h1.mul_const (Complex.log (t : ℂ))).mul_const (nicolasK t : ℂ)
      exact h2.congr_deriv (by ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound hbound_int hderiv_pt).2
  -- Algebraic identity: `t^z * (log t)^2 * nicolasK t = (ψ t - t) * t^(z - 2) * log t + (ψ t - t) * t^(z - 2)`
  have halg : ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ) =
      deriv nicolasE z + nicolasE z := by
    rw [(hasDerivAt_nicolasE hz).deriv]
    have heq : EqOn (fun t : ℝ => (t : ℂ) ^ z * (Complex.log (t : ℂ)) ^ 2 * (nicolasK t : ℂ))
        (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ) +
          ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
      intro t ht
      dsimp only
      have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
      have ht0c : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hlog0 : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by linarith [Set.mem_Ioi.mp ht])).ne'
      have hpow : (t : ℂ) ^ z = (t : ℂ) ^ (z - 2) * (t : ℂ) ^ 2 := by
        rw [← Complex.cpow_natCast (t : ℂ) 2, ← Complex.cpow_add _ _ ht0c]
        congr 1; ring
      dsimp only [nicolasK]
      rw [← Complex.ofReal_log ht0.le, hpow]
      push_cast
      field_simp [ht0c, hlog0]
    rw [setIntegral_congr_fun measurableSet_Ioi heq]
    have hint1 : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2) * Complex.log (t : ℂ))
        (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_log_pow_mul_rpow 1 (σ := z.re) hz (a := 3) (by norm_num)).const_mul (Real.log 4 + 5)).mono' ?_ ?_
      · exact (((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
          (measurable_ofReal_cpow_const _)).mul
          (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 < t := by linarith [Set.mem_Ioi.mp ht]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0, ← Complex.ofReal_log ht0.le,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1.le)]
        have hre : (z - 2).re = z.re - 2 := by simp
        rw [hre]
        calc |Chebyshev.psi t - t| * t ^ (z.re - 2) * Real.log t
            ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) * Real.log t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (psi_sub_self_le t ht1.le)
                (Real.rpow_nonneg ht0.le _)) (Real.log_nonneg ht1.le)
          _ = (Real.log 4 + 5) * (Real.log t ^ 1 * (t ^ (1 : ℝ) * t ^ (z.re - 2))) := by
              rw [pow_one, Real.rpow_one]; ring
          _ = (Real.log 4 + 5) * (Real.log t ^ 1 * t ^ (z.re - 1)) := by
              rw [← Real.rpow_add ht0]; congr 3; ring
    have hint2 : IntegrableOn (fun t : ℝ => ((Chebyshev.psi t - t : ℝ) : ℂ) * (t : ℂ) ^ (z - 2)) (Set.Ioi (3 : ℝ)) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul
        (Real.log 4 + 5)).mono' ?_ ?_
      · exact ((Complex.continuous_ofReal.measurable.comp (Chebyshev.psi_mono.measurable.sub measurable_id)).mul
          (measurable_ofReal_cpow_const _)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre : (z - 2).re = z.re - 2 := by simp
        rw [hre]
        calc |Chebyshev.psi t - t| * t ^ (z.re - 2)
            ≤ ((Real.log 4 + 5) * t) * t ^ (z.re - 2) :=
              mul_le_mul_of_nonneg_right (psi_sub_self_le t (by linarith [Set.mem_Ioi.mp ht])) (Real.rpow_nonneg ht0.le _)
          _ = (Real.log 4 + 5) * (t ^ (1 : ℝ) * t ^ (z.re - 2)) := by rw [Real.rpow_one]; ring
          _ = (Real.log 4 + 5) * t ^ (z.re - 1) := by rw [← Real.rpow_add ht0]; congr 2; ring
    exact integral_add hint1 hint2
  exact ⟨hT1, halg ▸ hT2⟩

private lemma fubini_nicolasM (hk_int : IntegrableOn nicolasK (Set.Ioi (3 : ℝ))) {z : ℂ} (hz : z.re < 0) :
    z * nicolasM z = nicolasT z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ) := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  -- Rewrite `z * nicolasM z` as an iterated integral over `Ioi 3 × Ioi 3` with indicator `{p | p.1 < p.2}`
  let μ : Measure ℝ := volume.restrict (Set.Ioi (3 : ℝ))
  let F : ℝ × ℝ → ℂ := fun p => if p.1 < p.2 then z * (p.1 : ℂ) ^ (z - 1) * (nicolasK p.2 : ℂ) else 0
  have hF_meas' : Measurable F := by
    have hk_meas : Measurable nicolasK := measurable_nicolasK
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} := isOpen_lt continuous_fst continuous_snd |>.measurableSet
    have hg : Measurable (fun p : ℝ × ℝ => z * (p.1 : ℂ) ^ (z - 1) * (nicolasK p.2 : ℂ)) :=
      (measurable_const.mul ((measurable_ofReal_cpow_const _).comp measurable_fst)).mul
        ((Complex.continuous_ofReal.measurable.comp hk_meas).comp measurable_snd)
    exact hg.piecewise hset measurable_const
  have hF_meas : AEStronglyMeasurable F (μ.prod μ) := hF_meas'.aestronglyMeasurable
  have hF_int : Integrable F (μ.prod μ) := by
    rw [integrable_prod_iff hF_meas]
    have hbound (x : ℝ) (hx : 3 < x) :
        ∫ t, ‖F (x, t)‖ ∂μ ≤ ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
      have hx0 : 0 < x := by linarith
      have hint_x : Integrable (fun t => ‖z‖ * x ^ (z.re - 1) * |nicolasK t|) μ :=
        hk_int.norm.const_mul (‖z‖ * x ^ (z.re - 1))
      calc ∫ t, ‖F (x, t)‖ ∂μ
          ≤ ∫ t, ‖z‖ * x ^ (z.re - 1) * |nicolasK t| ∂μ := by
            refine integral_mono_ae ?_ hint_x ?_
            · refine hint_x.mono' ((hF_meas'.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
              dsimp only [F]
              split_ifs
              · rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_mul,
                  Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
                simp [Complex.sub_re]
              · simp; positivity
            · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
              dsimp only [F]
              split_ifs
              · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
                  Complex.norm_real, Real.norm_eq_abs]
                simp [Complex.sub_re]
              · simp; positivity
        _ = ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
            rw [integral_const_mul]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hint_x : Integrable (fun t => ‖z‖ * x ^ (z.re - 1) * |nicolasK t|) μ :=
        hk_int.norm.const_mul (‖z‖ * x ^ (z.re - 1))
      refine hint_x.mono' ((hF_meas'.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      dsimp only [F]
      split_ifs
      · rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
          Complex.norm_real, Real.norm_eq_abs]
        simp [Complex.sub_re]
      · simp; positivity
    · have hint_outer : Integrable (fun x : ℝ => ‖z‖ * x ^ (z.re - 1) * ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|) μ :=
        ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul ‖z‖).mul_const _
      refine hint_outer.mono' ?_ ?_
      · exact hF_meas.norm.integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hbound x hx
  -- Left side: `∫ x, ∫ t, F (x, t) ∂μ ∂μ = z * nicolasM z`
  have hLHS : ∫ x, (∫ t, F (x, t) ∂μ) ∂μ = z * nicolasM z := by
    rw [nicolasM, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hinner : ∫ t, F (x, t) ∂μ = z * (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
      have h1 : (fun t : ℝ => F (x, t)) = (Set.Ioi x).indicator (fun t => z * (x : ℂ) ^ (z - 1) * (nicolasK t : ℂ)) := by
        ext t; simp [F, Set.indicator, Set.mem_Ioi]
      rw [h1, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (Set.mem_Ioi.mp hx).le),
        integral_const_mul, integral_ofReal_eq]
      rfl
    rw [hinner]; ring
  -- Right side: `∫ t, ∫ x, F (x, t) ∂μ ∂μ = nicolasT z - 3^z * J 3`
  have hRHS : ∫ t, (∫ x, F (x, t) ∂μ) ∂μ = nicolasT z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ) := by
    have hinner (t : ℝ) (ht : 3 < t) :
        ∫ x, F (x, t) ∂μ = ((t : ℂ) ^ z - (3 : ℂ) ^ z) * (nicolasK t : ℂ) := by
      have h1 : (fun x : ℝ => F (x, t)) = (Set.Iio t).indicator (fun x => z * (x : ℂ) ^ (z - 1) * (nicolasK t : ℂ)) := by
        ext x; simp [F, Set.indicator, Set.mem_Iio]
      rw [h1, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.Iio_inter_Ioi, integral_mul_const]
      congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
      have hder : ∀ x ∈ Set.uIcc (3 : ℝ) t, HasDerivAt (fun u : ℝ => (u : ℂ) ^ z) (z * (x : ℂ) ^ (z - 1)) x := by
        intro x hx
        have hx0 : 0 < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx0)
        simpa using ((hasDerivAt_id (x : ℂ)).cpow_const (c := z) hslit).comp_ofReal
      have hint_x : IntervalIntegrable (fun x : ℝ => z * (x : ℂ) ^ (z - 1)) volume 3 t := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun x hx => ?_)
        have hx0 : 0 < x := by
          rcases Set.mem_uIcc.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
        exact Or.inl (by simpa using hx0)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint_x
    have hcongr : ∫ t, (∫ x, F (x, t) ∂μ) ∂μ =
        ∫ t in Set.Ioi (3 : ℝ), ((t : ℂ) ^ z * (nicolasK t : ℂ) - (3 : ℂ) ^ z * (nicolasK t : ℂ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [hinner t ht]; ring
    rw [hcongr]
    have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) := by
      refine hk_int.norm.mono' ?_ ?_
      · exact ((measurable_ofReal_cpow_const _).mul
          (Complex.continuous_ofReal.measurable.comp measurable_nicolasK)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
        have ht0 : 0 < t := by linarith
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
        have hle : t ^ z.re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 hz.le
        simpa using mul_le_mul_of_nonneg_right hle (abs_nonneg (nicolasK t))
    have hint2 : IntegrableOn (fun t : ℝ => (3 : ℂ) ^ z * (nicolasK t : ℂ)) (Set.Ioi (3 : ℝ)) :=
      (hk_int.ofReal).const_mul ((3 : ℂ) ^ z)
    rw [integral_sub hint1 hint2, integral_const_mul, integral_ofReal_eq]
    rfl
  rw [← hLHS, ← hRHS]
  exact MeasureTheory.integral_integral_swap hF_int

private lemma tendsto_nicolasT_zero (hk_int : IntegrableOn nicolasK (Set.Ioi (3 : ℝ))) :
    Tendsto (fun x : ℝ => nicolasT (x : ℂ)) (𝓝[<] 0) (𝓝 (nicolasJ 3 : ℂ)) := by
  have h1 : (nicolasJ 3 : ℂ) = ∫ t in Set.Ioi (3 : ℝ), (nicolasK t : ℂ) := by
    rw [nicolasJ, ← integral_ofReal_eq]
  rw [h1]
  have hk_meas : Measurable nicolasK := measurable_nicolasK
  refine tendsto_integral_filter_of_dominated_convergence (fun t => |nicolasK t|) ?_ ?_ hk_int.norm ?_
  · exact Filter.Eventually.of_forall fun x =>
      ((measurable_ofReal_cpow_const _).mul
        (Complex.continuous_ofReal.measurable.comp hk_meas)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := by linarith [Set.mem_Ioi.mp ht]
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    have hle : t ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (Set.mem_Iio.mp hx).le
    simpa using mul_le_mul_of_nonneg_right hle (abs_nonneg (nicolasK t))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : (0 : ℝ) < t := by linarith [Set.mem_Ioi.mp ht]
    have ht0c : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hcont : Continuous (fun x : ℝ => (t : ℂ) ^ (x : ℂ) * (nicolasK t : ℂ)) :=
      (Complex.continuous_ofReal.const_cpow (Or.inl ht0c)).mul continuous_const
    simpa [Complex.cpow_zero] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/- ### Section 5: Landau's Positivity Principle for Mellin Transforms -/

private lemma iteratedDeriv_mellin_eq {X c' : ℝ} (hX : 1 < X) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x : ℝ, X < x → 0 ≤ g x)
    (hg_int : IntegrableOn (fun x : ℝ => x ^ (c' - 1) * g x) (Set.Ioi X)) :
    ∀ (n : ℕ) (z : ℂ), z.re < c' →
      iteratedDeriv n (fun w : ℂ => ∫ x in Set.Ioi X, (x : ℂ) ^ (w - 1) * (g x : ℂ)) z =
      ∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (z - 1) * (g x : ℂ) := by
  -- Helper: integrability of `(log x)^n * x^(r - 1) * g x` for any `r < c'`
  have hint_n (n : ℕ) {r : ℝ} (hr : r < c') :
      IntegrableOn (fun x : ℝ => (Real.log x) ^ n * x ^ (r - 1) * g x) (Set.Ioi X) := by
    obtain ⟨C, hC, hlog⟩ := log_pow_le_rpow n (α := c' - r) (by linarith)
    refine (hg_int.const_mul C).mono' ?_ ?_
    · have h0 : Measurable (fun x : ℝ => (Real.log x) ^ n) := Real.measurable_log.pow_const n
      have h1 : Measurable (fun x : ℝ => x ^ (r - 1)) := measurable_id.pow_const (r - 1)
      exact ((h0.mul h1).mul hg_meas).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 ≤ x := (hX.trans hx).le
      have hx0 : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hx1) n)
        (Real.rpow_nonneg hx0.le _)) (hg_nn x hx))]
      calc (Real.log x) ^ n * x ^ (r - 1) * g x
          ≤ (C * x ^ (c' - r)) * x ^ (r - 1) * g x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlog x hx1) (Real.rpow_nonneg hx0.le _)) (hg_nn x hx)
        _ = C * ((x ^ (c' - r) * x ^ (r - 1)) * g x) := by ring
        _ = C * (x ^ (c' - 1) * g x) := by rw [← Real.rpow_add hx0]; congr 3; ring
  -- Helper: `HasDerivAt` of `w ↦ ∫_X^∞ (log x)^n * x^(w - 1) * g x dx` on `{w | w.re < c'}`
  have hderiv_step (n : ℕ) {z : ℂ} (hz : z.re < c') :
      HasDerivAt (fun w : ℂ => ∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (w - 1) * (g x : ℂ))
        (∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (z - 1) * (g x : ℂ)) z := by
    set ε : ℝ := (c' - z.re) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    set r : ℝ := z.re + ε
    have hr : r < c' := by dsimp [r, ε]; linarith
    have hmeas (w : ℂ) : AEStronglyMeasurable
        (fun x : ℝ => (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (w - 1) * (g x : ℂ))
        (volume.restrict (Set.Ioi X)) :=
      ((((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).pow_const n).mul
        (measurable_ofReal_cpow_const _)).mul
        (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
    have hint0 : IntegrableOn (fun x : ℝ => (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (z - 1) * (g x : ℂ)) (Set.Ioi X) := by
      refine (hint_n n hz).mono' (hmeas z) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hX.trans hx
      have hx0 : 0 < x := by linarith
      rw [norm_mul, norm_mul, norm_pow, ← Complex.ofReal_log hx0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx1.le), abs_of_nonneg (hg_nn x hx),
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp [Complex.sub_re]
    have hmeas' : AEStronglyMeasurable
        (fun x : ℝ => (Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (z - 1) * (g x : ℂ))
        (volume.restrict (Set.Ioi X)) :=
      ((((Complex.measurable_log.comp Complex.continuous_ofReal.measurable).pow_const (n + 1)).mul
        (measurable_ofReal_cpow_const _)).mul
        (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
    have hbound : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ w ∈ Metric.ball z ε,
        ‖(Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (w - 1) * (g x : ℂ)‖ ≤
        (Real.log x) ^ (n + 1) * x ^ (r - 1) * g x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
      have hx1 : 1 < x := hX.trans hx
      have hx0 : 0 < x := by linarith
      have hwre : w.re ≤ r := by
        have h1 : |w.re - z.re| < ε := by
          calc |w.re - z.re| = |(w - z).re| := by simp
            _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
            _ = dist w z := (Complex.dist_eq w z).symm
            _ < ε := Metric.mem_ball.mp hw
        linarith [(abs_lt.mp h1).2]
      rw [norm_mul, norm_mul, norm_pow, ← Complex.ofReal_log hx0.le,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hx1.le), abs_of_nonneg (hg_nn x hx),
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (w - 1).re = w.re - 1 := by simp
      rw [hre]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (pow_nonneg (Real.log_nonneg hx1.le) _))
        (hg_nn x hx)
    have hderiv_pt : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ w ∈ Metric.ball z ε,
        HasDerivAt (fun u : ℂ => (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (u - 1) * (g x : ℂ))
          ((Complex.log (x : ℂ)) ^ (n + 1) * (x : ℂ) ^ (w - 1) * (g x : ℂ)) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w _
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [hX.trans hx]).ne'
      have h1 : HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1)) ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ)) w := by
        simpa [mul_comm] using ((hasDerivAt_id w).sub_const 1).const_cpow (Or.inl hx0)
      have h2 := (h1.const_mul ((Complex.log (x : ℂ)) ^ n)).mul_const (g x : ℂ)
      exact h2.congr_deriv (by rw [pow_succ]; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
      (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound (hint_n (n + 1) hr) hderiv_pt).2
  intro n
  induction n with
  | zero =>
    intro z _
    simp [iteratedDeriv_zero]
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun w : ℂ => ∫ x in Set.Ioi X, (x : ℂ) ^ (w - 1) * (g x : ℂ)) =ᶠ[𝓝 z]
        fun w : ℂ => ∫ x in Set.Ioi X, (Complex.log (x : ℂ)) ^ n * (x : ℂ) ^ (w - 1) * (g x : ℂ) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with w hw
      exact ih w hw
    rw [hev.deriv_eq]
    exact (hderiv_step n hz).deriv

private lemma landau_positivity_abscissa {X b δ : ℝ} (hX : 1 < X) (hb : 0 < b) (hδ : 0 < δ)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x : ℝ, X < x → 0 ≤ g x)
    (hg_int_neg : ∀ r : ℝ, r < 0 → IntegrableOn (fun x : ℝ => x ^ (r - 1) * g x) (Set.Ioi X))
    {L_ext : ℂ → ℂ} (hL_diff : DifferentiableOn ℂ L_ext {z : ℂ | z.re < b ∧ |z.im| < δ})
    (hL_eq : ∀ z : ℂ, z.re < 0 → |z.im| < δ →
      L_ext z = ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (g x : ℂ)) :
    ∀ r : ℝ, r < b → IntegrableOn (fun x : ℝ => x ^ (r - 1) * g x) (Set.Ioi X) := by
  let A : Set ℝ := {r : ℝ | r < b ∧ IntegrableOn (fun x : ℝ => x ^ (r - 1) * g x) (Set.Ioi X)}
  have hA_neg : ∀ r : ℝ, r < 0 → r ∈ A := fun r hr => ⟨lt_trans hr hb, hg_int_neg r hr⟩
  have hA_ne : A.Nonempty := ⟨-1, hA_neg (-1) (by norm_num)⟩
  have hA_bdd : BddAbove A := ⟨b, fun r hr => hr.1.le⟩
  set σ : ℝ := sSup A
  have hσ_nonneg : 0 ≤ σ := by
    by_contra hlt
    push_neg at hlt
    have hmem : σ / 2 ∈ A := hA_neg (σ / 2) (by linarith)
    have hle : σ / 2 ≤ σ := le_csSup hA_bdd hmem
    linarith
  have hσ_le : σ ≤ b := csSup_le hA_ne (fun r hr => hr.1.le)
  -- First show `σ = b` by contradiction
  have hσ_eq : σ = b := by
    by_contra hne
    have hσ_lt : σ < b := lt_of_le_of_ne hσ_le hne
    set ρ : ℝ := min δ (b - σ)
    have hρ : 0 < ρ := lt_min hδ (by linarith)
    set c : ℝ := σ - ρ / 8
    set r₁ : ℝ := σ + ρ / 8
    have hc_lt : c < σ := by dsimp [c]; linarith
    have hr₁_gt : σ < r₁ := by dsimp [r₁]; linarith
    have hr₁_lt : r₁ < b := by
      have : ρ ≤ b - σ := min_le_right _ _
      dsimp [r₁]; linarith
    -- Pick `c' ∈ A` with `c < c'`
    obtain ⟨c', hc'_mem, hc_lt_c'⟩ := exists_lt_of_lt_csSup hA_ne hc_lt
    -- Show `L_ext` agrees with `L` on the open strip `S_c' := {w | w.re < c' ∧ |w.im| < δ}`
    let L : ℂ → ℂ := fun w => ∫ x in Set.Ioi X, (x : ℂ) ^ (w - 1) * (g x : ℂ)
    let S_c' : Set ℂ := {w : ℂ | w.re < c' ∧ |w.im| < δ}
    have hSc'_open : IsOpen S_c' :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hSc'_conv : Convex ℝ S_c' :=
      (convex_halfSpace_re_lt c').inter
        (by
          intro u hu v hv a b ha hb hab
          change |((a : ℂ) * u + (b : ℂ) * v).im| < δ
          have hu' : |u.im| < δ := hu
          have hv' : |v.im| < δ := hv
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          calc |a * u.im + b * v.im| ≤ |a * u.im| + |b * v.im| := abs_add_le _ _
            _ = a * |u.im| + b * |v.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
            _ < a * δ + b * δ := by
                rcases eq_or_lt_of_le ha with rfl | ha'
                · have hb1 : b = 1 := by linarith
                  rw [hb1]; linarith [hv']
                · rcases eq_or_lt_of_le hb with rfl | hb'
                  · have ha1 : a = 1 := by linarith
                    rw [ha1]; linarith [hu']
                  · nlinarith [hu', hv']
            _ = δ := by nlinarith [hab])
    have hL_an_Sc' : AnalyticOnNhd ℂ L S_c' := by
      refine DifferentiableOn.analyticOnNhd (fun w hw => ?_) hSc'_open
      -- `L` is differentiable at `w` by `iteratedDeriv_mellin_eq` step 0 → 1? Let's just use `HasDerivAt` directly!
      have hd : DifferentiableAt ℂ L w := by
        -- From `iteratedDeriv_mellin_eq`, let's just prove `HasDerivAt L _ w` using `hint`
        set ε : ℝ := (c' - w.re) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith [hw.1]
        have hmeas (u : ℂ) : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (u - 1) * (g x : ℂ))
            (volume.restrict (Set.Ioi X)) :=
          ((measurable_ofReal_cpow_const _).mul
            (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
        have hint0 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (w - 1) * (g x : ℂ)) (Set.Ioi X) := by
          refine hc'_mem.2.mono' (hmeas w) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx1 : 1 < x := hX.trans hx
          have hx0 : 0 < x := by linarith
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (hg_nn x hx)]
          have hre : (w - 1).re = w.re - 1 := by simp
          rw [hre]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [hw.1])) (hg_nn x hx)
        have hmeas' : AEStronglyMeasurable
            (fun x : ℝ => (x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (g x : ℂ))
            (volume.restrict (Set.Ioi X)) :=
          (((measurable_ofReal_cpow_const _).mul
            (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
            (Complex.continuous_ofReal.measurable.comp hg_meas)).aestronglyMeasurable
        obtain ⟨C, hC, hlog⟩ := log_pow_le_rpow 1 (α := ε) hε
        have hbound_int : IntegrableOn (fun x : ℝ => C * (x ^ (c' - 1) * g x)) (Set.Ioi X) :=
          hc'_mem.2.const_mul C
        have hbound : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ u ∈ Metric.ball w ε,
            ‖(x : ℂ) ^ (u - 1) * Complex.log (x : ℂ) * (g x : ℂ)‖ ≤ C * (x ^ (c' - 1) * g x) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u hu
          have hx1 : 1 < x := hX.trans hx
          have hx0 : 0 < x := by linarith
          have hure : u.re ≤ w.re + ε := by
            have h1 : |u.re - w.re| < ε := by
              calc |u.re - w.re| = |(u - w).re| := by simp
                _ ≤ ‖u - w‖ := Complex.abs_re_le_norm _
                _ = dist u w := (Complex.dist_eq u w).symm
                _ < ε := Metric.mem_ball.mp hu
            linarith [(abs_lt.mp h1).2]
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_log hx0.le,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Real.log_nonneg hx1.le), abs_of_nonneg (hg_nn x hx)]
          have hre : (u - 1).re = u.re - 1 := by simp
          rw [hre]
          have hlog1 : Real.log x ≤ C * x ^ ε := by simpa [pow_one] using hlog x hx1.le
          calc x ^ (u.re - 1) * Real.log x * g x
              ≤ x ^ (w.re + ε - 1) * (C * x ^ ε) * g x :=
                mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
                  hlog1 (Real.log_nonneg hx1.le) (Real.rpow_nonneg hx0.le _)) (hg_nn x hx)
            _ = C * ((x ^ (w.re + ε - 1) * x ^ ε) * g x) := by ring
            _ = C * (x ^ (c' - 1) * g x) := by
                rw [← Real.rpow_add hx0]; congr 3; dsimp [ε]; ring
        have hderiv_pt : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)), ∀ u ∈ Metric.ball w ε,
            HasDerivAt (fun v : ℂ => (x : ℂ) ^ (v - 1) * (g x : ℂ))
              ((x : ℂ) ^ (u - 1) * Complex.log (x : ℂ) * (g x : ℂ)) u := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx u _
          have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [hX.trans hx]).ne'
          have h1 : HasDerivAt (fun v : ℂ => (x : ℂ) ^ (v - 1)) ((x : ℂ) ^ (u - 1) * Complex.log (x : ℂ)) u := by
            simpa [mul_comm] using ((hasDerivAt_id u).sub_const 1).const_cpow (Or.inl hx0)
          exact h1.mul_const _
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w hε)
          (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound hbound_int hderiv_pt).2.differentiableAt
      exact hd.differentiableWithinAt
    have hLext_an_Sc' : AnalyticOnNhd ℂ L_ext S_c' :=
      (hL_diff.mono fun w hw => ⟨lt_trans hw.1 hc'_mem.1, hw.2⟩).analyticOnNhd hSc'_open
    have hbase_pt : (((min (-1 : ℝ) (c' - 1) : ℝ) : ℂ)) ∈ S_c' := by
      refine ⟨?_, by simp [hδ]⟩
      show min (-1 : ℝ) (c' - 1) < c'
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hev_base : L_ext =ᶠ[𝓝 (((min (-1 : ℝ) (c' - 1) : ℝ) : ℂ))] L := by
      have hopen_neg : IsOpen {w : ℂ | w.re < 0 ∧ |w.im| < δ} :=
        (isOpen_lt Complex.continuous_re continuous_const).inter
          (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
      have hmem : (((min (-1 : ℝ) (c' - 1) : ℝ) : ℂ)) ∈ {w : ℂ | w.re < 0 ∧ |w.im| < δ} := by
        refine ⟨?_, by simp [hδ]⟩
        show min (-1 : ℝ) (c' - 1) < 0
        exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      filter_upwards [hopen_neg.mem_nhds hmem] with w hw
      exact hL_eq w hw.1 hw.2
    have hLext_eq_L : Set.EqOn L_ext L S_c' :=
      hLext_an_Sc'.eqOn_of_preconnected_of_eventuallyEq hL_an_Sc' hSc'_conv.isPreconnected hbase_pt hev_base
    -- Power series of `L_ext` at `c` on `ball c (3 * ρ / 8)`
    set R : NNReal := ⟨3 * ρ / 8, by positivity⟩
    have hball_sub : Metric.closedBall (c : ℂ) (R : ℝ) ⊆ {z : ℂ | z.re < b ∧ |z.im| < δ} := by
      intro z hz
      have hdist : ‖z - (c : ℂ)‖ ≤ 3 * ρ / 8 := by
        have h := Metric.mem_closedBall.mp hz
        rw [Complex.dist_eq] at h
        exact h
      have hre : z.re < b := by
        have h1 : |z.re - c| ≤ 3 * ρ / 8 := by
          calc |z.re - c| = |(z - (c : ℂ)).re| := by simp
            _ ≤ ‖z - (c : ℂ)‖ := Complex.abs_re_le_norm _
            _ ≤ 3 * ρ / 8 := hdist
        have hρb : ρ ≤ b - σ := min_le_right _ _
        dsimp [c] at h1
        linarith [(abs_le.mp h1).2]
      have him : |z.im| < δ := by
        have h1 : |z.im| ≤ 3 * ρ / 8 := by
          calc |z.im| = |(z - (c : ℂ)).im| := by simp
            _ ≤ ‖z - (c : ℂ)‖ := Complex.abs_im_le_norm _
            _ ≤ 3 * ρ / 8 := hdist
        have hρδ : ρ ≤ δ := min_le_left _ _
        linarith
      exact ⟨hre, him⟩
    have hfps := (hL_diff.mono hball_sub).hasFPowerSeriesOnBall (show (0 : ℝ) < (R : ℝ) by change 0 < 3 * ρ / 8; positivity)
    have hmem_ball : ((r₁ - c : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm, ENNReal.ofReal_lt_coe_iff (by positivity)]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [r₁, c]; linarith)]
      change r₁ - c < 3 * ρ / 8
      dsimp [r₁, c]; linarith
    have hsum_fps : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * iteratedDeriv n L_ext (c : ℂ)) * ((r₁ - c : ℝ) : ℂ) ^ n) := by
      have hs := (hfps.hasSum_iteratedFDeriv hmem_ball).summable
      refine hs.congr fun n => ?_
      have hmap : iteratedFDeriv ℂ n L_ext (c : ℂ) (fun _ : Fin n => ((r₁ - c : ℝ) : ℂ)) =
          ((r₁ - c : ℝ) : ℂ) ^ n * iteratedDeriv n L_ext (c : ℂ) := by
        have h1 : (fun _ : Fin n => ((r₁ - c : ℝ) : ℂ)) = fun _ : Fin n => ((r₁ - c : ℝ) : ℂ) • (1 : ℂ) := by
          ext _; simp
        rw [h1, (iteratedFDeriv ℂ n L_ext (c : ℂ)).map_smul_univ, ← iteratedDeriv_eq_iteratedFDeriv]
        simp [smul_eq_mul]
      rw [hmap, smul_eq_mul]
      ring
    -- Identify `iteratedDeriv n L_ext c = (∫_X^∞ (log x)^n * x^(c-1) * g x dx : ℂ)`
    have hc_in_Sc' : (c : ℂ) ∈ S_c' := ⟨by simpa using hc_lt_c', by simp [hδ]⟩
    have hderiv_eq (n : ℕ) :
        iteratedDeriv n L_ext (c : ℂ) =
        ((∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x : ℝ) : ℂ) := by
      have hev_c : L_ext =ᶠ[𝓝 (c : ℂ)] L := by
        filter_upwards [hSc'_open.mem_nhds hc_in_Sc'] with w hw using hLext_eq_L hw
      rw [hev_c.iteratedDeriv_eq n, iteratedDeriv_mellin_eq hX hg_meas hg_nn hc'_mem.2 n (c : ℂ) (by simpa using hc_lt_c')]
      rw [← integral_ofReal_eq]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : 0 < x := by linarith [hX.trans hx]
      rw [← Complex.ofReal_log hx0.le]
      push_cast
      rw [Complex.ofReal_cpow hx0.le]
      push_cast; rfl
    -- Take real parts: `fun n => (r₁ - c)^n / n! * ∫_X^∞ (log x)^n * x^(c - 1) * g x dx` is summable in `ℝ`
    have hsum_real : Summable (fun n : ℕ =>
        ((r₁ - c) ^ n / (n.factorial : ℝ)) * ∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x) := by
      have hre := Complex.reCLM.summable hsum_fps
      refine hre.congr fun n => ?_
      rw [hderiv_eq n]
      simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
      have hcast : (((n.factorial : ℂ)⁻¹ * ((∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x : ℝ) : ℂ)) *
          ((r₁ - c : ℝ) : ℂ) ^ n) =
          ((((r₁ - c) ^ n / (n.factorial : ℝ)) * ∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
    -- Apply Tonelli (`lintegral_tsum`) to prove `IntegrableOn (fun x => x^(r₁ - 1) * g x) (Ioi X)`
    have hr₁_int : IntegrableOn (fun x : ℝ => x ^ (r₁ - 1) * g x) (Set.Ioi X) := by
      refine ⟨(((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hg_meas).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hnn_term (n : ℕ) (x : ℝ) (hx : X < x) :
          0 ≤ ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x) := by
        have hx1 : 1 < x := hX.trans hx
        have hx0 : 0 < x := by linarith
        have hrc : 0 ≤ r₁ - c := by dsimp [r₁, c]; linarith
        exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hx1.le) n)
          (Real.rpow_nonneg hx0.le _)) (hg_nn x hx))
      have hpointwise : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi X)),
          ‖x ^ (r₁ - 1) * g x‖ₑ = ∑' n : ℕ,
            ENNReal.ofReal (((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := hX.trans hx
        have hx0 : 0 < x := by linarith
        have hpos : 0 ≤ x ^ (r₁ - 1) * g x := mul_nonneg (Real.rpow_nonneg hx0.le _) (hg_nn x hx)
        rw [Real.enorm_eq_ofReal hpos]
        have hexp : x ^ (r₁ - 1) * g x =
            ∑' n : ℕ, ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x) := by
          have h1 : Real.exp ((r₁ - c) * Real.log x) = ∑' n : ℕ, ((r₁ - c) * Real.log x) ^ n / (n.factorial : ℝ) := by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          have h2 : x ^ (r₁ - 1) = Real.exp ((r₁ - c) * Real.log x) * x ^ (c - 1) := by
            rw [mul_comm (r₁ - c), ← Real.rpow_def_of_pos hx0, ← Real.rpow_add hx0]
            congr 1; ring
          rw [h2, h1, ← tsum_mul_right, ← tsum_mul_right]
          refine tsum_congr fun n => ?_
          rw [mul_pow]; ring
        rw [hexp, ENNReal.ofReal_tsum_of_nonneg (fun n => hnn_term n x hx)]
        -- Summability of the pointwise exponential series
        have hs := (NormedSpace.expSeries_div_summable (𝔸 := ℝ) ((r₁ - c) * Real.log x)).mul_right (x ^ (c - 1) * g x)
        refine hs.congr fun n => ?_
        rw [mul_pow]; ring
      rw [lintegral_congr_ae hpointwise]
      have hpow_c : Measurable (fun x : ℝ => x ^ (c - 1)) :=
        (measurable_id : Measurable (fun x : ℝ => x)).pow_const (c - 1)
      have hmeas_term (n : ℕ) : Measurable (fun x : ℝ =>
          ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x)) := by
        have hlog_n : Measurable (fun x : ℝ => (Real.log x) ^ n) := Real.measurable_log.pow_const n
        exact measurable_const.mul ((hlog_n.mul hpow_c).mul hg_meas)
      rw [lintegral_tsum (fun n => (hmeas_term n).ennreal_ofReal.aemeasurable)]
      have hterm_eq (n : ℕ) :
          ∫⁻ x in Set.Ioi X, ENNReal.ofReal (((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x)) =
          ENNReal.ofReal (((r₁ - c) ^ n / (n.factorial : ℝ)) * ∫ x in Set.Ioi X, (Real.log x) ^ n * x ^ (c - 1) * g x) := by
        have hint_term : IntegrableOn (fun x : ℝ => ((r₁ - c) ^ n / (n.factorial : ℝ)) * ((Real.log x) ^ n * x ^ (c - 1) * g x))
            (Set.Ioi X) := by
          obtain ⟨C, hC, hlog⟩ := log_pow_le_rpow n (α := c' - c) (by linarith)
          refine ((hc'_mem.2.const_mul C).const_mul ((r₁ - c) ^ n / (n.factorial : ℝ))).mono' ?_ ?_
          · exact (hmeas_term n).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hx1 : 1 < x := hX.trans hx
            have hx0 : 0 < x := by linarith
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn_term n x hx)]
            refine mul_le_mul_of_nonneg_left ?_ (by have hrc : 0 ≤ r₁ - c := (by dsimp [r₁, c]; linarith); positivity)
            calc (Real.log x) ^ n * x ^ (c - 1) * g x
                ≤ (C * x ^ (c' - c)) * x ^ (c - 1) * g x :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hlog x hx1.le) (Real.rpow_nonneg hx0.le _)) (hg_nn x hx)
              _ = C * ((x ^ (c' - c) * x ^ (c - 1)) * g x) := by ring
              _ = C * (x ^ (c' - 1) * g x) := by rw [← Real.rpow_add hx0]; congr 3; ring
        rw [← ofReal_integral_eq_lintegral_ofReal hint_term
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hnn_term n x hx)]
        rw [integral_const_mul]
      simp_rw [hterm_eq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
        refine mul_nonneg (by have hrc : 0 ≤ r₁ - c := (by dsimp [r₁, c]; linarith); positivity) ?_
        refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
        have hx1 : 1 < x := hX.trans hx
        have hx0 : 0 < x := by linarith
        exact mul_nonneg (mul_nonneg (pow_nonneg (Real.log_nonneg hx1.le) n) (Real.rpow_nonneg hx0.le _)) (hg_nn x hx))
        hsum_real]
      exact ENNReal.ofReal_lt_top
    have hr₁_mem : r₁ ∈ A := ⟨hr₁_lt, hr₁_int⟩
    have hle : r₁ ≤ σ := le_csSup hA_bdd hr₁_mem
    linarith
  -- Now for any `r < b = σ`, pick `r' ∈ A` with `r < r'` and compare
  intro r hr
  rw [← hσ_eq] at hr
  obtain ⟨r', hr'_mem, hrr'⟩ := exists_lt_of_lt_csSup hA_ne hr
  refine hr'_mem.2.mono' ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hg_meas).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hX.trans hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (hg_nn x hx))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)) (hg_nn x hx)

end LagariasLandauH1

/- ### Section 6: Main Theorem `OMA.solution` -/

open Real Complex Filter MeasureTheory Set Topology LagariasLandauH1 in
theorem OMA.solution :
    OMA.R_RiemannHypothesis_lagarias_criterion_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro b hb0 hbh hpos
  -- Case split on whether `nicolasK` is integrable on `Ioi 3`
  by_cases hk_int : IntegrableOn nicolasK (Set.Ioi (3 : ℝ))
  · -- Integrable branch: build analytic continuation of `M` on a strip `S_δ` around `(-∞, b)`
    obtain ⟨δ, hδ, hE_diff⟩ := exists_strip_differentiableOn_E_ext (b := b) (by linarith)
    let S : Set ℂ := {z : ℂ | z.re < b ∧ |z.im| < δ}
    have hS_open : IsOpen S :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hS_neg_open : IsOpen {z : ℂ | z.re < 0 ∧ |z.im| < δ} :=
      (isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
    have hS_neg_conv : Convex ℝ {z : ℂ | z.re < 0 ∧ |z.im| < δ} :=
      (convex_halfSpace_re_lt 0).inter
        (by
          intro u hu v hv a c ha hc hac
          change |((a : ℂ) * u + (c : ℂ) * v).im| < δ
          have hu' : |u.im| < δ := hu
          have hv' : |v.im| < δ := hv
          simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          calc |a * u.im + c * v.im| ≤ |a * u.im| + |c * v.im| := abs_add_le _ _
            _ = a * |u.im| + c * |v.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
            _ < a * δ + c * δ := by
                rcases eq_or_lt_of_le ha with rfl | ha'
                · have hc1 : c = 1 := by linarith
                  rw [hc1]; linarith [hv']
                · rcases eq_or_lt_of_le hc with rfl | hc'
                  · have ha1 : a = 1 := by linarith
                    rw [ha1]; linarith [hu']
                  · nlinarith [hu', hv']
            _ = δ := by nlinarith [hac])
    have hE_an : AnalyticOnNhd ℂ E_ext S := hE_diff.analyticOnNhd hS_open
    have hE_sum_diff : DifferentiableOn ℂ (fun z => deriv E_ext z + E_ext z) S :=
      (hE_an.deriv.add hE_an).differentiableOn
    -- First primitive `T1_ext` of `E_ext' + E_ext` on `S`, matching `deriv nicolasT (-1)` at `-1`
    obtain ⟨P1, hP1_at, hP1_deriv⟩ := exists_primitive_on_strip hδ hE_sum_diff (x₀ := -1) (by linarith)
    let T1_ext : ℂ → ℂ := fun z => deriv nicolasT (-1 : ℂ) + P1 z
    have hT1_diff : DifferentiableOn ℂ T1_ext S := fun z hz =>
      ((hasDerivAt_const z _).add (hP1_deriv z hz.1 hz.2)).differentiableAt.differentiableWithinAt
    have hT1_eq : ∀ z : ℂ, z.re < 0 → |z.im| < δ → T1_ext z = deriv nicolasT z := by
      let D1 : ℂ → ℂ := fun z => T1_ext z - deriv nicolasT z
      have hD1_const : ∀ z ∈ {w : ℂ | w.re < 0 ∧ |w.im| < δ}, D1 z = D1 (-1 : ℂ) := by
        intro z hz
        refine hS_neg_conv.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := D1) ?_ ?_ hz (by simp [hδ])
        · refine (hT1_diff.mono fun w hw => ⟨lt_trans hw.1 hb0, hw.2⟩).sub fun w hw => ?_
          have h1 := (hasDerivAt_nicolasT_and_second hw.1).2
          have hev : deriv nicolasT =ᶠ[𝓝 w] fun u => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ u * Complex.log (t : ℂ) * (nicolasK t : ℂ) := by
            filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw.1] with u hu
            exact (hasDerivAt_nicolasT_and_second hu).1.deriv
          exact (h1.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
        · intro w hw
          have h1 : HasDerivAt T1_ext (deriv E_ext w + E_ext w) w :=
            (hP1_deriv w (lt_trans hw.1 hb0) hw.2).const_add (deriv nicolasT (-1 : ℂ))
          have h2 : HasDerivAt (deriv nicolasT) (deriv nicolasE w + nicolasE w) w := by
            have hev : deriv nicolasT =ᶠ[𝓝 w] fun u => ∫ t in Set.Ioi (3 : ℝ), (t : ℂ) ^ u * Complex.log (t : ℂ) * (nicolasK t : ℂ) := by
              filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw.1] with u hu
              exact (hasDerivAt_nicolasT_and_second hu).1.deriv
            exact (hasDerivAt_nicolasT_and_second hw.1).2.congr_of_eventuallyEq hev
          have hevE : nicolasE =ᶠ[𝓝 w] E_ext := by
            filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw.1] with u hu
            exact nicolasE_eq_E_ext hu
          have hsub : HasDerivAt D1 0 w := by
            have h3 := h1.fun_sub h2
            rw [hevE.deriv_eq, nicolasE_eq_E_ext hw.1, sub_self] at h3
            exact h3
          rw [fderivWithin_of_isOpen hS_neg_open hw, hsub.hasFDerivAt.fderiv]
          ext; simp
      intro z hz1 hz2
      have h0 : D1 (-1 : ℂ) = 0 := by
        have hP1' : P1 (-1 : ℂ) = 0 := by simpa using hP1_at
        simp [D1, T1_ext, hP1']
      have h1 := hD1_const z ⟨hz1, hz2⟩
      rw [h0] at h1
      exact sub_eq_zero.mp h1
    -- Second primitive `T_ext` of `T1_ext` on `S`, matching `nicolasT (-1)` at `-1`
    obtain ⟨P2, hP2_at, hP2_deriv⟩ := exists_primitive_on_strip hδ hT1_diff (x₀ := -1) (by linarith)
    let T_ext : ℂ → ℂ := fun z => nicolasT (-1 : ℂ) + P2 z
    have hT_diff : DifferentiableOn ℂ T_ext S := fun z hz =>
      ((hasDerivAt_const z _).add (hP2_deriv z hz.1 hz.2)).differentiableAt.differentiableWithinAt
    have hT_eq : ∀ z : ℂ, z.re < 0 → |z.im| < δ → T_ext z = nicolasT z := by
      let D2 : ℂ → ℂ := fun z => T_ext z - nicolasT z
      have hD2_const : ∀ z ∈ {w : ℂ | w.re < 0 ∧ |w.im| < δ}, D2 z = D2 (-1 : ℂ) := by
        intro z hz
        refine hS_neg_conv.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (f := D2) ?_ ?_ hz (by simp [hδ])
        · exact (hT_diff.mono fun w hw => ⟨lt_trans hw.1 hb0, hw.2⟩).sub fun w hw =>
            (hasDerivAt_nicolasT_and_second hw.1).1.differentiableAt.differentiableWithinAt
        · intro w hw
          have h1 : HasDerivAt T_ext (T1_ext w) w :=
            (hP2_deriv w (lt_trans hw.1 hb0) hw.2).const_add (nicolasT (-1 : ℂ))
          have h2 : HasDerivAt nicolasT (deriv nicolasT w) w :=
            (hasDerivAt_nicolasT_and_second hw.1).1.differentiableAt.hasDerivAt
          have hsub : HasDerivAt D2 0 w := by
            have h3 := h1.fun_sub h2
            rw [hT1_eq w hw.1 hw.2, sub_self] at h3
            exact h3
          rw [fderivWithin_of_isOpen hS_neg_open hw, hsub.hasFDerivAt.fderiv]
          ext; simp
      intro z hz1 hz2
      have h0 : D2 (-1 : ℂ) = 0 := by
        have hP2' : P2 (-1 : ℂ) = 0 := by simpa using hP2_at
        simp [D2, T_ext, hP2']
      have h1 := hD2_const z ⟨hz1, hz2⟩
      rw [h0] at h1
      exact sub_eq_zero.mp h1
    -- Removable singularity at `0`: `T_ext 0 = nicolasJ 3`
    have hT0 : T_ext 0 = (nicolasJ 3 : ℂ) := by
      have hcont : ContinuousAt (fun x : ℝ => T_ext (x : ℂ)) 0 :=
        ((hT_diff.differentiableAt (hS_open.mem_nhds ⟨by simpa using hb0, by simpa using hδ⟩)).continuousAt).comp
          Complex.continuous_ofReal.continuousAt
      have htend1 : Tendsto (fun x : ℝ => T_ext (x : ℂ)) (𝓝[<] 0) (𝓝 (T_ext 0)) := by
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have htend2 : Tendsto (fun x : ℝ => T_ext (x : ℂ)) (𝓝[<] 0) (𝓝 (nicolasJ 3 : ℂ)) := by
        refine (tendsto_nicolasT_zero hk_int).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hT_eq (x : ℂ) (by simpa using hx) (by simpa using hδ)).symm
      exact tendsto_nhds_unique htend1 htend2
    -- `M_ext z := dslope (fun z => T_ext z - 3^z * J 3) 0 z` is differentiable on `S` and equals `nicolasM` on `S ∩ {Re z < 0}`
    let H : ℂ → ℂ := fun z => T_ext z - (3 : ℂ) ^ z * (nicolasJ 3 : ℂ)
    have hH_diff : DifferentiableOn ℂ H S :=
      hT_diff.sub ((differentiable_id.const_cpow (Or.inl (by norm_num))).mul_const _).differentiableOn
    have hH0 : H 0 = 0 := by simp [H, hT0]
    let M_ext : ℂ → ℂ := dslope H 0
    have hM_ext_diff : DifferentiableOn ℂ M_ext S :=
      (Complex.differentiableOn_dslope (hS_open.mem_nhds ⟨by simpa using hb0, by simpa using hδ⟩)).mpr hH_diff
    have hM_ext_eq : ∀ z : ℂ, z.re < 0 → |z.im| < δ → M_ext z = nicolasM z := by
      intro z hz1 hz2
      have hz0 : z ≠ 0 := by intro h; rw [h] at hz1; simp at hz1
      dsimp only [M_ext]
      rw [dslope_of_ne _ hz0, slope_def_field, sub_zero, hH0, sub_zero]
      dsimp only [H]
      rw [hT_eq z hz1 hz2, ← fubini_nicolasM hk_int hz1, mul_div_cancel_left₀ _ hz0]
    -- Choose `X ≥ 3` beyond eventual positivity threshold of `g(x) = J(x) + x^(-b)`
    obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hpos
    set X : ℝ := max 3 X₀
    have hX3 : 3 ≤ X := le_max_left _ _
    have hX1 : 1 < X := by linarith
    let g : ℝ → ℝ := fun x => nicolasJ x + x ^ (-b)
    have hg_nn : ∀ x : ℝ, X < x → 0 ≤ g x := fun x hx =>
      hX₀ x (le_trans (le_max_right _ _) hx.le)
    -- Measurability & boundedness of `nicolasJ` on `Ioi 3`
    have hJ_cont : ContinuousOn nicolasJ (Set.Ici (3 : ℝ)) := by
      have hJ_eq (x : ℝ) (hx : 3 ≤ x) : nicolasJ x = nicolasJ 3 - ∫ t in (3 : ℝ)..x, nicolasK t := by
        have hu : Set.Ioc (3 : ℝ) x ∪ Set.Ioi x = Set.Ioi (3 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hx
        have hdisj : Disjoint (Set.Ioc (3 : ℝ) x) (Set.Ioi x) := Set.Ioc_disjoint_Ioi_same
        have hsplit : nicolasJ 3 = (∫ t in Set.Ioc (3 : ℝ) x, nicolasK t) + nicolasJ x := by
          dsimp only [nicolasJ]
          rw [← hu, setIntegral_union hdisj measurableSet_Ioi
            (nicolasK_integrableOn_Ioc hx) (hk_int.mono_set (Set.Ioi_subset_Ioi hx))]
        rw [intervalIntegral.integral_of_le hx]
        linarith
      have hcont_int : ContinuousOn (fun x : ℝ => ∫ t in (3 : ℝ)..x, nicolasK t) (Set.Ici (3 : ℝ)) := by
        intro x hx
        have h1 := intervalIntegral.continuousOn_primitive_interval'
          (f := nicolasK) (μ := volume) (a := 3) (b₁ := 3) (b₂ := x + 1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Set.mem_Ici.mp hx])).mpr
            (nicolasK_integrableOn_Ioc (by linarith [Set.mem_Ici.mp hx])))
          (by rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx])]; exact ⟨le_rfl, by linarith [Set.mem_Ici.mp hx]⟩)
        have hx_in : x ∈ Set.uIcc (3 : ℝ) (x + 1) := by
          rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx])]; exact ⟨hx, by linarith⟩
        exact (h1 x hx_in).mono_of_mem_nhdsWithin (by
          rw [Set.uIcc_of_le (by linarith [Set.mem_Ici.mp hx])]
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : x < x + 1))] with y hy1 hy2
          exact ⟨hy1, hy2.le⟩)
      exact (continuousOn_const.sub hcont_int).congr fun x hx => hJ_eq x hx
    have hJ_ext_cont : Continuous (fun x : ℝ => nicolasJ (max 3 x)) :=
      hJ_cont.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 3 x)
    have hJ_meas : Measurable (fun x : ℝ => if 3 ≤ x then nicolasJ x else 0) := by
      have heq : (fun x : ℝ => if 3 ≤ x then nicolasJ x else 0) =
          Set.piecewise (Set.Ici (3 : ℝ)) (fun x => nicolasJ (max 3 x)) (fun _ => 0) := by
        ext x
        by_cases hx : 3 ≤ x
        · simp [Set.piecewise, hx, max_eq_right hx]
        · simp [Set.piecewise, hx]
      rw [heq]
      exact hJ_ext_cont.measurable.piecewise measurableSet_Ici measurable_const
    have hJ_bdd : ∀ x : ℝ, 3 ≤ x → |nicolasJ x| ≤ ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| := by
      intro x hx
      dsimp only [nicolasJ]
      calc |∫ t in Set.Ioi x, nicolasK t|
          ≤ ∫ t in Set.Ioi x, |nicolasK t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Set.Ioi (3 : ℝ), |nicolasK t| :=
            setIntegral_mono_set hk_int.norm (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hx))
    -- Use `g̃ := fun x => (if 3 ≤ x then nicolasJ x else 0) + x ^ (-b)` so `Measurable g̃` holds everywhere
    let g' : ℝ → ℝ := fun x => (if 3 ≤ x then nicolasJ x else 0) + x ^ (-b)
    have hg'_meas : Measurable g' := hJ_meas.add ((measurable_id : Measurable (fun x : ℝ => x)).pow_const (-b))
    have hg'_eq (x : ℝ) (hx : X < x) : g' x = g x := by
      dsimp only [g', g]; rw [if_pos (by linarith)]
    have hg'_nn (x : ℝ) (hx : X < x) : 0 ≤ g' x := by
      rw [hg'_eq x hx]; exact hg_nn x hx
    have hg'_int_neg : ∀ r : ℝ, r < 0 → IntegrableOn (fun x : ℝ => x ^ (r - 1) * g' x) (Set.Ioi X) := by
      intro r hr
      set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
      have hCJ : 0 ≤ C_J := integral_nonneg fun _ => abs_nonneg _
      have hint1 : IntegrableOn (fun x : ℝ => (C_J + 1) * x ^ (r - 1)) (Set.Ioi X) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : r - 1 < -1) (by linarith)).const_mul (C_J + 1)
      refine hint1.mono' ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hg'_meas).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hxX : X < x := hx
      have hx0 : 0 < x := by linarith
      have hx3 : 3 ≤ x := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      have hg_le : |g' x| ≤ C_J + 1 := by
        rw [hg'_eq x hx]
        have hxb : |x ^ (-b)| ≤ 1 := by
          rw [abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        exact (abs_add_le _ _).trans (add_le_add (hJ_bdd x hx3) hxb)
      calc x ^ (r - 1) * |g' x| ≤ x ^ (r - 1) * (C_J + 1) :=
            mul_le_mul_of_nonneg_left hg_le (Real.rpow_nonneg hx0.le _)
        _ = (C_J + 1) * x ^ (r - 1) := mul_comm _ _
    -- Define `L_ext z := M_ext z - ∫_{3..X} x^(z-1) J x dx + X^(z-b) / (b - z)`
    let compactPart : ℂ → ℂ := fun z => ∫ x in Set.Ioc (3 : ℝ) X, (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)
    have hcompact_diff : Differentiable ℂ compactPart := by
      intro z₀
      set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
      have hCJ : 0 ≤ C_J := integral_nonneg fun _ => abs_nonneg _
      have hmeas (w : ℂ) : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioc (3 : ℝ) X)) := by
        have hcongr : (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioc (3 : ℝ) X)]
            fun x : ℝ => (x : ℂ) ^ (w - 1) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [if_pos hx.1.le]
        exact (((measurable_ofReal_cpow_const _).mul
          (Complex.continuous_ofReal.measurable.comp hJ_meas)).aestronglyMeasurable).congr hcongr.symm
      have hint0 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * (nicolasJ x : ℂ)) (Set.Ioc (3 : ℝ) X) := by
        refine (integrableOn_const (C := X ^ (|z₀.re| + 2) * C_J) (by simp)).mono' (hmeas z₀) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx0 : 0 < x := by linarith [hx.1]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
        have hre : (z₀ - 1).re = z₀.re - 1 := by simp
        rw [hre]
        have hpow : x ^ (z₀.re - 1) ≤ X ^ (|z₀.re| + 2) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith [le_abs_self z₀.re])).trans
            (Real.rpow_le_rpow hx0.le hx.2 (by positivity))
        exact mul_le_mul hpow (hJ_bdd x hx.1.le) (abs_nonneg _) (by positivity)
      have hmeas' : AEStronglyMeasurable
          (fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioc (3 : ℝ) X)) := by
        have hcongr : (fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioc (3 : ℝ) X)]
            fun x : ℝ => (x : ℂ) ^ (z₀ - 1) * Complex.log (x : ℂ) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [if_pos hx.1.le]
        exact ((((measurable_ofReal_cpow_const _).mul
          (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
          (Complex.continuous_ofReal.measurable.comp hJ_meas)).aestronglyMeasurable).congr hcongr.symm
      have hbound : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc (3 : ℝ) X)), ∀ w ∈ Metric.ball z₀ 1,
          ‖(x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)‖ ≤
          X ^ (|z₀.re| + 2) * Real.log X * C_J := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx w hw
        have hx0 : 0 < x := by linarith [hx.1]
        have hwre : w.re - 1 ≤ |z₀.re| + 2 := by
          have h1 : |w.re - z₀.re| < 1 := by
            calc |w.re - z₀.re| = |(w - z₀).re| := by simp
              _ ≤ ‖w - z₀‖ := Complex.abs_re_le_norm _
              _ = dist w z₀ := (Complex.dist_eq w z₀).symm
              _ < 1 := Metric.mem_ball.mp hw
          linarith [(abs_lt.mp h1).2, le_abs_self z₀.re]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_log hx0.le,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by linarith [hx.1]))]
        have hre : (w - 1).re = w.re - 1 := by simp
        rw [hre]
        have hpow : x ^ (w.re - 1) ≤ X ^ (|z₀.re| + 2) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) hwre).trans
            (Real.rpow_le_rpow hx0.le hx.2 (by positivity))
        have hlog : Real.log x ≤ Real.log X := Real.log_le_log hx0 hx.2
        exact mul_le_mul (mul_le_mul hpow hlog (Real.log_nonneg (by linarith [hx.1])) (by positivity))
          (hJ_bdd x hx.1.le) (abs_nonneg _)
          (mul_nonneg (Real.rpow_nonneg (by linarith [hx.1, hx.2]) _) (Real.log_nonneg (by linarith [hx.1, hx.2])))
      have hderiv_pt : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioc (3 : ℝ) X)), ∀ w ∈ Metric.ball z₀ 1,
          HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1) * (nicolasJ x : ℂ))
            ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx w _
        have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [hx.1]).ne'
        have h1 : HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1)) ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ)) w := by
          simpa [mul_comm] using ((hasDerivAt_id w).sub_const 1).const_cpow (Or.inl hx0)
        exact h1.mul_const _
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
        (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound
        (integrableOn_const (by simp)) hderiv_pt).2.differentiableAt
    let L_ext : ℂ → ℂ := fun z => M_ext z - compactPart z + (X : ℂ) ^ (z - (b : ℂ)) / ((b : ℂ) - z)
    have hL_ext_diff : DifferentiableOn ℂ L_ext S := by
      refine (hM_ext_diff.sub hcompact_diff.differentiableOn).add ?_
      intro z hz
      have hbz : (b : ℂ) - z ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith [hz.1]
      have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < X by linarith).ne'
      have hnum : DifferentiableAt ℂ (fun w : ℂ => (X : ℂ) ^ (w - (b : ℂ))) z :=
        (differentiableAt_id.sub (differentiableAt_const _)).const_cpow (Or.inl hX0)
      have hden : DifferentiableAt ℂ (fun w : ℂ => (b : ℂ) - w) z :=
        (differentiableAt_const _).sub differentiableAt_id
      exact (hnum.div hden hbz).differentiableWithinAt
    have hL_ext_eq : ∀ z : ℂ, z.re < 0 → |z.im| < δ →
        L_ext z = ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (g' x : ℂ) := by
      intro z hz1 hz2
      dsimp only [L_ext]
      rw [hM_ext_eq z hz1 hz2]
      have hint_J3 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (Set.Ioi (3 : ℝ)) := by
        set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
        refine ((integrableOn_Ioi_rpow_of_lt (by linarith : z.re - 1 < -1) (by norm_num : (0 : ℝ) < 3)).const_mul C_J).mono' ?_ ?_
        · have hcongr : (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioi (3 : ℝ))]
              fun x : ℝ => (x : ℂ) ^ (z - 1) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            rw [if_pos (Set.mem_Ioi.mp hx).le]
          exact (((measurable_ofReal_cpow_const _).mul
            (Complex.continuous_ofReal.measurable.comp hJ_meas)).aestronglyMeasurable).congr hcongr.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
          have hre : (z - 1).re = z.re - 1 := by simp
          rw [hre, mul_comm]
          exact mul_le_mul_of_nonneg_right (hJ_bdd x (Set.mem_Ioi.mp hx).le) (Real.rpow_nonneg hx0.le _)
      have hsplit_M : nicolasM z - compactPart z = ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
        have hu : Set.Ioc (3 : ℝ) X ∪ Set.Ioi X = Set.Ioi (3 : ℝ) := Set.Ioc_union_Ioi_eq_Ioi hX3
        have hdisj : Disjoint (Set.Ioc (3 : ℝ) X) (Set.Ioi X) := Set.Ioc_disjoint_Ioi_same
        have h1 : nicolasM z = compactPart z + ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) := by
          dsimp only [nicolasM, compactPart]
          rw [← hu, setIntegral_union hdisj measurableSet_Ioi
            (hint_J3.mono_set Set.Ioc_subset_Ioi_self) (hint_J3.mono_set (Set.Ioi_subset_Ioi hX3))]
        linear_combination h1
      have hpow_int : ∫ x in Set.Ioi X, (x : ℂ) ^ (z - 1) * ((x ^ (-b) : ℝ) : ℂ) =
          (X : ℂ) ^ (z - (b : ℂ)) / ((b : ℂ) - z) := by
        have heq : EqOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * ((x ^ (-b) : ℝ) : ℂ))
            (fun x : ℝ => (x : ℂ) ^ (z - (b : ℂ) - 1)) (Set.Ioi X) := by
          intro x hx
          dsimp only
          have hx0 : 0 < x := by linarith [hX1.trans hx]
          have hx0c : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
          rw [Complex.ofReal_cpow hx0.le, ← Complex.cpow_add _ _ hx0c]
          congr 1; push_cast; ring
        rw [setIntegral_congr_fun measurableSet_Ioi heq]
        have h1 := integral_Ioi_cpow_of_lt (a := z - (b : ℂ) - 1) (c := X) (by simp; linarith) (by linarith)
        have h2 : -(X : ℂ) ^ (z - (b : ℂ) - 1 + 1) / (z - (b : ℂ) - 1 + 1) =
            (X : ℂ) ^ (z - (b : ℂ)) / ((b : ℂ) - z) := by
          have hexp : z - (b : ℂ) - 1 + 1 = z - (b : ℂ) := by ring
          rw [hexp, show (b : ℂ) - z = -(z - (b : ℂ)) by ring, div_neg, neg_div]
        exact h1.trans h2
      rw [hsplit_M, ← hpow_int]
      have hint_JX : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (Set.Ioi X) :=
        hint_J3.mono_set (Set.Ioi_subset_Ioi hX3)
      have hint_pow : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * ((x ^ (-b) : ℝ) : ℂ)) (Set.Ioi X) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : z.re - b - 1 < -1) (by linarith)).mono' ?_ ?_
        · exact ((measurable_ofReal_cpow_const _).mul
            (Complex.continuous_ofReal.measurable.comp (Measurable.pow_const (f := fun x : ℝ => x) measurable_id (-b)))).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := by linarith [hX1.trans hx]
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
          have hre : (z - 1).re = z.re - 1 := by simp
          rw [hre]
          exact le_of_eq (by rw [← Real.rpow_add hx0]; congr 1; ring)
      rw [← integral_add hint_JX hint_pow]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [hg'_eq x hx]
      dsimp only [g]; push_cast; ring
    -- Apply Landau's positivity principle!
    have hLandau := landau_positivity_abscissa hX1 hb0 hδ hg'_meas hg'_nn hg'_int_neg hL_ext_diff hL_ext_eq
    -- Deduce `IntegrableOn (fun x => x^(r - 1) * |nicolasJ x|) (Ioi 3)` for every `r < b`
    have hJ_int_all (r : ℝ) (hr : r < b) :
        IntegrableOn (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) (Set.Ioi (3 : ℝ)) := by
      have hIoiX : IntegrableOn (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) (Set.Ioi X) := by
        have hint_g := hLandau r hr
        have hint_xb : IntegrableOn (fun x : ℝ => x ^ (r - b - 1)) (Set.Ioi X) :=
          integrableOn_Ioi_rpow_of_lt (by linarith : r - b - 1 < -1) (by linarith)
        have hint_dom : IntegrableOn (fun x : ℝ => x ^ (r - 1) * g' x + 2 * x ^ (r - b - 1)) (Set.Ioi X) :=
          hint_g.add (hint_xb.const_mul 2)
        refine hint_dom.mono' ?_ ?_
        · have hcongr : (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) =ᵐ[volume.restrict (Set.Ioi X)]
              fun x : ℝ => x ^ (r - 1) * |if 3 ≤ x then nicolasJ x else 0| := by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hxX : X < x := hx
            rw [if_pos (by linarith)]
          exact ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hJ_meas.abs).aestronglyMeasurable).congr hcongr.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : 0 < x := by linarith [hX1.trans hx]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (abs_nonneg _))]
          have hJ_le : |nicolasJ x| ≤ g' x + 2 * x ^ (-b) := by
            rw [hg'_eq x hx]
            have hgnn : 0 ≤ nicolasJ x + x ^ (-b) := hg_nn x hx
            have hxb0 : 0 ≤ x ^ (-b) := Real.rpow_nonneg hx0.le _
            rw [abs_le]; constructor <;> dsimp [g] <;> linarith
          calc x ^ (r - 1) * |nicolasJ x|
              ≤ x ^ (r - 1) * (g' x + 2 * x ^ (-b)) :=
                mul_le_mul_of_nonneg_left hJ_le (Real.rpow_nonneg hx0.le _)
            _ = x ^ (r - 1) * g' x + 2 * (x ^ (r - 1) * x ^ (-b)) := by ring
            _ = x ^ (r - 1) * g' x + 2 * x ^ (r - b - 1) := by rw [← Real.rpow_add hx0]; congr 3; ring
      have hIoc : IntegrableOn (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) (Set.Ioc (3 : ℝ) X) := by
        set C_J : ℝ := ∫ t in Set.Ioi (3 : ℝ), |nicolasK t|
        refine (integrableOn_const (C := X ^ (|r| + 2) * C_J) (by simp)).mono' ?_ ?_
        · have hcongr : (fun x : ℝ => x ^ (r - 1) * |nicolasJ x|) =ᵐ[volume.restrict (Set.Ioc (3 : ℝ) X)]
              fun x : ℝ => x ^ (r - 1) * |if 3 ≤ x then nicolasJ x else 0| := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            rw [if_pos hx.1.le]
          exact ((((measurable_id : Measurable (fun x : ℝ => x)).pow_const _).mul hJ_meas.abs).aestronglyMeasurable).congr hcongr.symm
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx0 : 0 < x := by linarith [hx.1]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) (abs_nonneg _))]
          have hpow : x ^ (r - 1) ≤ X ^ (|r| + 2) :=
            (Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith [le_abs_self r])).trans
              (Real.rpow_le_rpow hx0.le hx.2 (by positivity))
          exact mul_le_mul hpow (hJ_bdd x hx.1.le) (abs_nonneg _) (by positivity)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hX3]
      exact hIoc.union hIoiX
    -- Therefore `nicolasM` itself is differentiable (hence analytic) on `{z | z.re < b}`!
    have hM_diff_all : DifferentiableOn ℂ nicolasM {z : ℂ | z.re < b} := by
      intro z hz
      have hz' : z.re < b := hz
      set ε : ℝ := (b - z.re) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      set r' : ℝ := z.re + 2 * ε
      have hr' : r' < b := by dsimp [r', ε]; linarith
      have hmeas (w : ℂ) : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioi (3 : ℝ))) := by
        have hcongr : (fun x : ℝ => (x : ℂ) ^ (w - 1) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioi (3 : ℝ))]
            fun x : ℝ => (x : ℂ) ^ (w - 1) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [if_pos (Set.mem_Ioi.mp hx).le]
        exact (((measurable_ofReal_cpow_const _).mul
          (Complex.continuous_ofReal.measurable.comp hJ_meas)).aestronglyMeasurable).congr hcongr.symm
      have hint0 : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (Set.Ioi (3 : ℝ)) := by
        refine (hJ_int_all z.re hz).mono' (hmeas z) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.norm_real, Real.norm_eq_abs]
        simp [Complex.sub_re]
      have hmeas' : AEStronglyMeasurable
          (fun x : ℝ => (x : ℂ) ^ (z - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ))
          (volume.restrict (Set.Ioi (3 : ℝ))) := by
        have hcongr : (fun x : ℝ => (x : ℂ) ^ (z - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) =ᵐ[volume.restrict (Set.Ioi (3 : ℝ))]
            fun x : ℝ => (x : ℂ) ^ (z - 1) * Complex.log (x : ℂ) * ((if 3 ≤ x then nicolasJ x else 0 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [if_pos (Set.mem_Ioi.mp hx).le]
        exact ((((measurable_ofReal_cpow_const _).mul
          (Complex.measurable_log.comp Complex.continuous_ofReal.measurable)).mul
          (Complex.continuous_ofReal.measurable.comp hJ_meas)).aestronglyMeasurable).congr hcongr.symm
      obtain ⟨C, hC, hlog⟩ := log_pow_le_rpow 1 (α := ε) hε
      have hbound_int : IntegrableOn (fun x : ℝ => C * (x ^ (r' - 1) * |nicolasJ x|)) (Set.Ioi (3 : ℝ)) :=
        (hJ_int_all r' hr').const_mul C
      have hbound : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
          ‖(x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)‖ ≤ C * (x ^ (r' - 1) * |nicolasJ x|) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w hw
        have hx1 : 1 < x := by linarith [Set.mem_Ioi.mp hx]
        have hx0 : 0 < x := by linarith
        have hwre : w.re ≤ z.re + ε := by
          have h1 : |w.re - z.re| < ε := by
            calc |w.re - z.re| = |(w - z).re| := by simp
              _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
              _ = dist w z := (Complex.dist_eq w z).symm
              _ < ε := Metric.mem_ball.mp hw
          linarith [(abs_lt.mp h1).2]
        rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, ← Complex.ofReal_log hx0.le,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx1.le)]
        have hre : (w - 1).re = w.re - 1 := by simp
        rw [hre]
        have hlog1 : Real.log x ≤ C * x ^ ε := by simpa [pow_one] using hlog x hx1.le
        calc x ^ (w.re - 1) * Real.log x * |nicolasJ x|
            ≤ x ^ (z.re + ε - 1) * (C * x ^ ε) * |nicolasJ x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
                hlog1 (Real.log_nonneg hx1.le) (Real.rpow_nonneg hx0.le _)) (abs_nonneg _)
          _ = C * ((x ^ (z.re + ε - 1) * x ^ ε) * |nicolasJ x|) := by ring
          _ = C * (x ^ (r' - 1) * |nicolasJ x|) := by rw [← Real.rpow_add hx0]; congr 3; dsimp [r']; ring
      have hderiv_pt : ∀ᵐ (x : ℝ) ∂(volume.restrict (Set.Ioi (3 : ℝ))), ∀ w ∈ Metric.ball z ε,
          HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1) * (nicolasJ x : ℂ))
            ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ) * (nicolasJ x : ℂ)) w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx w _
        have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < x by linarith [Set.mem_Ioi.mp hx]).ne'
        have h1 : HasDerivAt (fun u : ℂ => (x : ℂ) ^ (u - 1)) ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ)) w := by
          simpa [mul_comm] using ((hasDerivAt_id w).sub_const 1).const_cpow (Or.inl hx0)
        exact h1.mul_const _
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hε)
        (Filter.Eventually.of_forall hmeas) hint0 hmeas' hbound hbound_int hderiv_pt).2.differentiableAt.differentiableWithinAt
    have hM_an_all : AnalyticOnNhd ℂ nicolasM {z : ℂ | z.re < b} :=
      hM_diff_all.analyticOnNhd (isOpen_lt Complex.continuous_re continuous_const)
    exact ⟨nicolasM, fun z hz => hM_an_all z hz, fun _ _ => rfl⟩
  · -- Non-integrable branch: `J x = 0` for all `x ≥ 3`, so `M = 0` and `F := 0` works
    refine ⟨fun _ => 0, fun z _ => analyticAt_const, fun z _ => ?_⟩
    symm
    change ∫ x in Set.Ioi (3 : ℝ), (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ) = 0
    have hzero : EqOn (fun x : ℝ => (x : ℂ) ^ (z - 1) * (nicolasJ x : ℂ)) (fun _ => 0) (Set.Ioi (3 : ℝ)) := by
      intro x hx
      dsimp only
      rw [nicolasJ_eq_zero_of_not_integrable hk_int (Set.mem_Ioi.mp hx).le]
      simp
    rw [setIntegral_congr_fun measurableSet_Ioi hzero, integral_zero]
