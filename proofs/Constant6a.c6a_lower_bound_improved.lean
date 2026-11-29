import FormalConjectures.OptimizationConstants.«6a»
import Mathlib

/-!
# Proof of `Constant6a.c6a_lower_bound_improved` (`0.38272 < C6a`)

Self-contained elementary Lean 4 proof of `0.38272 < C6a` (proving `38273 / 100000 ≤ C6a`)
via a finite `2^n`-coin conditionally i.i.d. entropy coupling (Liu's Example 5 with smooth
quadratic perturbation `f(s) = (7/10) * s * (1 - s)` mixed with the independent coupling at
weight `θ = 3/20`), proved via:
1. Exact global log-submodularity `∂²/(∂s ∂t) log h((1-s)(1-t)(1 + (49/100) s t)) ≤ 0` on `(0, 1)^2`,
   established purely algebraically via a 9-term positive Bernstein identity and a 3-square SOS.
2. Three analytical boundary lemmas (corner `u, v ≤ 1/100`, strip `v ≤ 1/5000 ∧ 1/100 ≤ u`,
   tail `u + v ≥ 20`) plus a witness-free on-the-fly fixed-point adaptive box verifier `checkBox`
   verified directly by kernel `rfl` (zero `native_decide`, zero external table).
-/

namespace C6aProof

open Finset Real

-- ============================================================================
-- SECTION 1: Binary entropy `h`, transformed entropy `F`, and elementary bounds
-- ============================================================================

noncomputable def h (x : ℝ) : ℝ :=
  -x * log x - (1 - x) * log (1 - x)

lemma h_zero : h 0 = 0 := by simp [h]

lemma h_one : h 1 = 0 := by simp [h]

lemma h_symm (x : ℝ) : h (1 - x) = h x := by
  unfold h
  have : 1 - (1 - x) = x := by ring
  rw [this]; ring

lemma h_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ h x := by
  unfold h
  have h1 : 0 ≤ -x * log x := by
    rcases hx0.eq_or_lt with rfl | _
    · simp
    · have := log_nonpos hx0 hx1; nlinarith
  have h2 : 0 ≤ -(1 - x) * log (1 - x) := by
    rcases hx1.eq_or_lt with rfl | _
    · simp
    · have hp : 0 < 1 - x := by linarith
      have := log_nonpos hp.le (by linarith); nlinarith
  linarith

lemma h_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < h x := by
  unfold h
  have := log_neg hx0 hx1
  have := log_neg (by linarith : 0 < 1 - x) (by linarith)
  nlinarith

lemma h_le_tangent {p m : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hm0 : 0 < m) (hm1 : m < 1) :
    h p ≤ h m + log ((1 - m) / m) * (p - m) := by
  have hm1p : 0 < 1 - m := by linarith
  have ht1 : p * log m ≤ p * log p + (m - p) := by
    rcases hp0.eq_or_lt with rfl | hpp
    · simp; linarith
    · have hle := log_le_sub_one_of_pos (div_pos hm0 hpp)
      rw [log_div hm0.ne' hpp.ne'] at hle
      have := mul_le_mul_of_nonneg_left hle hpp.le
      have : p * (m / p - 1) = m - p := by field_simp
      linarith
  have ht2 : (1 - p) * log (1 - m) ≤ (1 - p) * log (1 - p) + (p - m) := by
    rcases hp1.eq_or_lt with rfl | hplt
    · simp; linarith
    · have hp1p : 0 < 1 - p := by linarith
      have hle := log_le_sub_one_of_pos (div_pos hm1p hp1p)
      rw [log_div hm1p.ne' hp1p.ne'] at hle
      have := mul_le_mul_of_nonneg_left hle hp1p.le
      have : (1 - p) * ((1 - m) / (1 - p) - 1) = p - m := by field_simp; ring
      linarith
  have hdiv : log ((1 - m) / m) = log (1 - m) - log m :=
    log_div hm1p.ne' hm0.ne'
  unfold h; rw [hdiv]; linarith

lemma sum_mul_h_le {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    ∑ i ∈ s, w i * h (p i) ≤ h (∑ i ∈ s, w i * p i) := by
  set m := ∑ i ∈ s, w i * p i
  have hm0 : 0 ≤ m := sum_nonneg fun i hi => mul_nonneg (hw i hi) (hp0 i hi)
  have hm1 : m ≤ 1 := by
    calc m ≤ ∑ i ∈ s, w i * 1 := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hp1 i hi) (hw i hi)
      _ = 1 := by simp [hsum]
  rcases hm0.eq_or_lt with hmz | hm_pos
  · have hzero : ∀ i ∈ s, w i * h (p i) = 0 := fun i hi => by
      have hwp := (sum_eq_zero_iff_of_nonneg fun j hj => mul_nonneg (hw j hj) (hp0 j hj)).mp hmz.symm i hi
      rcases mul_eq_zero.mp hwp with hwi | hpi
      · simp [hwi]
      · simp [hpi, h_zero]
    rw [sum_eq_zero hzero, ← hmz, h_zero]
  · rcases hm1.eq_or_lt with hmo | hm_lt
    · have hone : ∀ i ∈ s, w i * h (p i) = 0 := fun i hi => by
        have hs0 : ∑ j ∈ s, w j * (1 - p j) = 0 := by
          have : ∑ j ∈ s, w j * (1 - p j) = (∑ j ∈ s, w j) - ∑ j ∈ s, w j * p j := by
            simp [mul_sub, sum_sub_distrib]
          linarith [this, hsum, hmo]
        have hwp := (sum_eq_zero_iff_of_nonneg fun j hj =>
          mul_nonneg (hw j hj) (sub_nonneg.mpr (hp1 j hj))).mp hs0 i hi
        rcases mul_eq_zero.mp hwp with hwi | hpi
        · simp [hwi]
        · have : p i = 1 := by linarith
          simp [this, h_one]
      rw [sum_eq_zero hone, hmo, h_one]
    · set c := log ((1 - m) / m)
      calc ∑ i ∈ s, w i * h (p i)
          ≤ ∑ i ∈ s, w i * (h m + c * (p i - m)) :=
            sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h_le_tangent (hp0 i hi) (hp1 i hi) hm_pos hm_lt) (hw i hi)
        _ = ∑ i ∈ s, (w i * h m + c * (w i * p i) - w i * (c * m)) := by
            refine sum_congr rfl fun i _ => ?_; ring
        _ = (∑ i ∈ s, w i) * h m + c * (∑ i ∈ s, w i * p i) - (∑ i ∈ s, w i) * (c * m) := by
            rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_mul]
        _ = h m := by rw [hsum]; simp only [m]; ring

lemma sum_mul_h_le_weighted {ι : Type*} (s : Finset ι) (w p : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1) :
    ∑ i ∈ s, w i * h (p i) ≤ (∑ i ∈ s, w i) * h ((∑ i ∈ s, w i * p i) / (∑ i ∈ s, w i)) := by
  set W := ∑ i ∈ s, w i
  have hW0 : 0 ≤ W := sum_nonneg hw
  rcases hW0.eq_or_lt with hWz | hWp
  · have hzero : ∀ i ∈ s, w i * h (p i) = 0 := fun i hi => by
      have := (sum_eq_zero_iff_of_nonneg hw).mp hWz.symm i hi; simp [this]
    rw [sum_eq_zero hzero, ← hWz, zero_mul]
  · have hnorm : ∑ i ∈ s, (w i / W) = 1 := by rw [← sum_div, div_self hWp.ne']
    have hjen := sum_mul_h_le s (fun i => w i / W) p (fun i hi => div_nonneg (hw i hi) hWp.le) hnorm hp0 hp1
    have harg : ∑ i ∈ s, (w i / W) * p i = (∑ i ∈ s, w i * p i) / W := by simp_rw [div_mul_eq_mul_div, ← sum_div]
    rw [harg] at hjen
    have hmul := mul_le_mul_of_nonneg_left hjen hWp.le
    have hlhs : W * ∑ i ∈ s, (w i / W) * h (p i) = ∑ i ∈ s, w i * h (p i) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; field_simp [hWp.ne']
    linarith

noncomputable def F (u : ℝ) : ℝ := u - (exp u - 1) * log (1 - exp (-u))
noncomputable def Fp (u : ℝ) : ℝ := -exp u * log (1 - exp (-u))

lemma F_eq_h_div {u : ℝ} : F u = h (exp (-u)) / exp (-u) := by
  unfold F h
  have hx := exp_pos (-u)
  have hm : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hd : exp (-u) * (exp u - 1) = 1 - exp (-u) := by linarith
  rw [log_exp]; field_simp [hx.ne']
  have : exp (-u) * (u - (exp u - 1) * log (1 - exp (-u))) =
      u * exp (-u) - exp (-u) * (exp u - 1) * log (1 - exp (-u)) := by ring
  rw [this, hd]

lemma neg_log_one_sub_ge {z : ℝ} (hz1 : z < 1) : z ≤ -log (1 - z) := by
  linarith [log_le_sub_one_of_pos (show 0 < 1 - z by linarith)]

lemma neg_log_one_sub_le {z : ℝ} (hz1 : z < 1) : -log (1 - z) ≤ z / (1 - z) := by
  have hp : 0 < 1 - z := by linarith
  have h1 := log_le_sub_one_of_pos (div_pos one_pos hp)
  rw [log_div one_ne_zero hp.ne', log_one, zero_sub] at h1
  have : 1 / (1 - z) - 1 = z / (1 - z) := by field_simp [hp.ne']; ring
  linarith

lemma neg_log_one_sub_le_quad {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    -log (1 - z) ≤ z + z ^ 2 / (2 * (1 - z)) := by
  let g : ℝ → ℝ := fun t => t + t ^ 2 / (2 * (1 - t)) + log (1 - t)
  have hg : ∀ t ∈ Set.Icc 0 z, HasDerivAt g (t ^ 2 / (2 * (1 - t) ^ 2)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h1m := (hasDerivAt_id t).const_sub 1
    have hq := (by simpa using hasDerivAt_pow 2 t : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t).div
      (by simpa using h1m.const_mul 2 : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (-2) t) (by linarith)
    have hs := ((hasDerivAt_id t).add hq).add (h1m.log h1t.ne')
    exact hs.congr_deriv (by simp only [id]; field_simp [h1t.ne']; ring)
  have h0 := (monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hg t (interior_subset ht)).deriv]; positivity))
    ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0.le
  simp only [g, zero_pow two_ne_zero, zero_div, add_zero, sub_zero, log_one] at h0
  linarith

lemma hasDerivAt_F {u : ℝ} (hu : 0 < u) : HasDerivAt F (Fp u) u := by
  have hexp_lt : exp (-u) < 1 := by rw [exp_lt_one_iff]; linarith
  have h1m : 0 < 1 - exp (-u) := by linarith
  have hprod : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have hd_emu : HasDerivAt (fun x : ℝ => 1 - exp (-x)) (exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp.const_sub 1
  have hd := (hasDerivAt_id u).sub (((hasDerivAt_exp u).sub_const 1).mul (hd_emu.log h1m.ne'))
  have hval : 1 - (exp u * log (1 - exp (-u)) +
      (exp u - 1) * (exp (-u) / (1 - exp (-u)))) = Fp u := by
    unfold Fp; have : (exp u - 1) * exp (-u) = 1 - exp (-u) := by linarith
    field_simp [h1m.ne']; nlinarith [hprod]
  rw [hval] at hd; exact hd

lemma hasDerivAt_Fp {u : ℝ} (hu : 0 < u) :
    HasDerivAt Fp (exp u * (-log (1 - exp (-u)) - exp (-u) / (1 - exp (-u)))) u := by
  have hexp_lt : exp (-u) < 1 := by rw [exp_lt_one_iff]; linarith
  have h1m : 0 < 1 - exp (-u) := by linarith
  have hd_emu : HasDerivAt (fun x : ℝ => 1 - exp (-x)) (exp (-u)) u := by
    simpa using (hasDerivAt_id u).neg.exp.const_sub 1
  have hd := (hasDerivAt_exp u).neg.mul (hd_emu.log h1m.ne')
  exact hd.congr_deriv (by change -exp u * log (1 - exp (-u)) + -exp u * (exp (-u) / (1 - exp (-u))) = _; ring)

lemma Fp_pos {u : ℝ} (hu : 0 < u) : 0 < Fp u := by
  unfold Fp
  have hexp_lt : exp (-u) < 1 := by rw [exp_lt_one_iff]; linarith
  have hlog := log_neg (by linarith : 0 < 1 - exp (-u)) (by linarith [exp_pos (-u)])
  nlinarith [exp_pos u]

lemma F_strictMono : StrictMonoOn F (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun u hu => (hasDerivAt_F hu).continuousAt.continuousWithinAt
  · intro u hu
    have hu' : 0 < u := by simpa [interior_Ioi] using hu
    rw [(hasDerivAt_F hu').deriv]; exact Fp_pos hu'

lemma Fp_antitone : AntitoneOn Fp (Set.Ioi 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun u hu => (hasDerivAt_Fp hu).continuousAt.continuousWithinAt
  · intro u hu; exact (hasDerivAt_Fp (by simpa [interior_Ioi] using hu : 0 < u)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : 0 < u := by simpa [interior_Ioi] using hu
    rw [(hasDerivAt_Fp hu').deriv]
    have hle := neg_log_one_sub_le (show exp (-u) < 1 by rw [exp_lt_one_iff]; linarith)
    nlinarith [exp_pos u]

lemma F_le_tangent {u m : ℝ} (hu : 0 < u) (hm : 0 < m) : F u ≤ F m + Fp m * (u - m) := by
  rcases lt_trichotomy u m with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F Fp hlt
      (fun x hx => (hasDerivAt_F (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_F (lt_trans hu hx.1))
    have hanti := Fp_antitone (lt_trans hu hc.1) hm hc.2.le
    have hne : m - u ≠ 0 := by linarith
    field_simp [hne] at hslope; nlinarith
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope F Fp hgt
      (fun x hx => (hasDerivAt_F (lt_of_lt_of_le hm hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => hasDerivAt_F (lt_trans hm hx.1))
    have hanti := Fp_antitone hm (lt_trans hm hc.1) hc.1.le
    have hne : u - m ≠ 0 := by linarith
    field_simp [hne] at hslope; nlinarith

lemma F_secant_le {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * F a + t * F b ≤ F ((1 - t) * a + t * b) := by
  set x := (1 - t) * a + t * b
  rcases ht0.eq_or_lt with rfl | ht0'; · simp [x]
  rcases ht1.eq_or_lt with rfl | ht1'; · simp [x]
  have hax : a < x := by nlinarith
  have hxb : x < b := by nlinarith
  obtain ⟨c1, hc1, hs1⟩ := exists_hasDerivAt_eq_slope F Fp hax
    (fun z hz => (hasDerivAt_F (lt_of_lt_of_le ha hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_F (lt_trans ha hz.1))
  obtain ⟨c2, hc2, hs2⟩ := exists_hasDerivAt_eq_slope F Fp hxb
    (fun z hz => (hasDerivAt_F (lt_trans ha (lt_of_lt_of_le hax hz.1))).continuousAt.continuousWithinAt)
    (fun z hz => hasDerivAt_F (lt_trans ha (lt_trans hax hz.1)))
  have hanti := Fp_antitone (lt_trans ha hc1.1) (lt_trans ha (lt_trans hax hc2.1)) (le_of_lt (lt_trans hc1.2 hc2.1))
  have h1 : F x - F a = Fp c1 * (t * (b - a)) := by
    have : x - a = t * (b - a) := by ring
    have hne : x - a ≠ 0 := by linarith
    field_simp [hne] at hs1; rw [this] at hs1; linarith
  have h2 : F b - F x = Fp c2 * ((1 - t) * (b - a)) := by
    have : b - x = (1 - t) * (b - a) := by ring
    have hne : b - x ≠ 0 := by linarith
    field_simp [hne] at hs2; rw [this] at hs2; linarith
  have hmul := mul_le_mul_of_nonneg_right hanti (show 0 ≤ t * (1 - t) * (b - a) by nlinarith)
  nlinarith

lemma F_pos {u : ℝ} (hu : 0 < u) : 0 < F u := by
  rw [F_eq_h_div]
  exact div_pos (h_pos (exp_pos (-u)) (by rw [exp_lt_one_iff]; linarith)) (exp_pos (-u))

lemma F_ge_add_one_sub_exp {u : ℝ} (hu : 0 < u) : u + 1 - exp (-u) ≤ F u := by
  unfold F
  have hlog := neg_log_one_sub_ge (show exp (-u) < 1 by rw [exp_lt_one_iff]; linarith)
  have hprod : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have he : 1 < exp u := by rw [one_lt_exp_iff]; exact hu
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ exp u - 1 by linarith)]

lemma F_le_add_one {u : ℝ} (hu : 0 < u) : F u ≤ u + 1 := by
  unfold F
  have hz1 : exp (-u) < 1 := by rw [exp_lt_one_iff]; linarith
  have hlog := neg_log_one_sub_le hz1
  have hprod : exp u * exp (-u) = 1 := by rw [← exp_add]; simp
  have he : 1 < exp u := by rw [one_lt_exp_iff]; exact hu
  have h1 : (exp u - 1) * (exp (-u) / (1 - exp (-u))) = 1 := by
    field_simp [(by linarith : 1 - exp (-u) ≠ 0)]; linarith
  nlinarith [mul_le_mul_of_nonneg_left hlog (show 0 ≤ exp u - 1 by linarith)]

-- ============================================================================
-- SECTION 2: Inequality I (Exact global log-submodularity, ZERO grids!)
-- ============================================================================

noncomputable def f (s : ℝ) : ℝ := (7 / 10 : ℝ) * s * (1 - s)
noncomputable def pfn (s t : ℝ) : ℝ := (1 - s) * (1 - t) + f s * f t
noncomputable def gfn (s : ℝ) : ℝ := sqrt (h (pfn s s))

lemma pfn_eq (s t : ℝ) : pfn s t = (1 - s) * (1 - t) * (1 + (49 / 100 : ℝ) * s * t) := by
  unfold pfn f; ring

lemma f_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : 0 ≤ f s ∧ f s ≤ s ∧ f s ≤ 1 - s := by
  unfold f; exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

lemma pfn_pos_lt_one {s t : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    0 < pfn s t ∧ pfn s t < 1 := by
  refine ⟨by rw [pfn_eq]; positivity, ?_⟩
  have := f_bounds hs0.le hs1.le; have := f_bounds ht0.le ht1.le
  unfold pfn; nlinarith

lemma poly_bridge_ineq1 {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 + (49 / 100 : ℝ) * s * t) * (1 + (49 / 100 : ℝ) * (1 - 2 * s) * (1 - 2 * t)) ≤
    (1 + (1 - s) * (1 - t)) * (1 + (49 / 100 : ℝ) * t * (2 * s - 1)) *
      (1 + (49 / 100 : ℝ) * s * (2 * t - 1)) := by
  set u := 1 - s; set v := 1 - t
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hid :
      (1 + u * v) * (1 + (49 / 100 : ℝ) * t * (2 * s - 1)) * (1 + (49 / 100 : ℝ) * s * (2 * t - 1)) -
      (1 + (49 / 100 : ℝ) * s * t) * (1 + (49 / 100 : ℝ) * (1 - 2 * s) * (1 - 2 * t)) =
      u * v * ((51 / 100 : ℝ) * u ^ 2 * v ^ 2 + (53 / 100 : ℝ) * u ^ 2 * v * t + (1 / 50 : ℝ) * u ^ 2 * t ^ 2 +
        (53 / 100 : ℝ) * u * s * v ^ 2 + (22801 / 10000 : ℝ) * u * s * v * t + (12699 / 10000 : ℝ) * u * s * t ^ 2 +
        (1 / 50 : ℝ) * s ^ 2 * v ^ 2 + (12699 / 10000 : ℝ) * s ^ 2 * v * t + (17301 / 10000 : ℝ) * s ^ 2 * t ^ 2) := by
    simp only [u, v]; ring
  have hpos : 0 ≤ u * v * ((51 / 100 : ℝ) * u ^ 2 * v ^ 2 + (53 / 100 : ℝ) * u ^ 2 * v * t + (1 / 50 : ℝ) * u ^ 2 * t ^ 2 +
        (53 / 100 : ℝ) * u * s * v ^ 2 + (22801 / 10000 : ℝ) * u * s * v * t + (12699 / 10000 : ℝ) * u * s * t ^ 2 +
        (1 / 50 : ℝ) * s ^ 2 * v ^ 2 + (12699 / 10000 : ℝ) * s ^ 2 * v * t + (17301 / 10000 : ℝ) * s ^ 2 * t ^ 2) := by
    positivity
  linarith

lemma entropy_bridge_ineq1 {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    1 + z ≤ z * log ((1 - z) / z) / h z + 1 / ((1 - z) * log ((1 - z) / z)) := by
  have h1z : 0 < 1 - z := by linarith
  have hratio : 1 < (1 - z) / z := by rw [one_lt_div hz0]; linarith
  set A := log ((1 - z) / z)
  have hA : 0 < A := log_pos hratio
  set L := -log (1 - z)
  have hL_ge : z ≤ L := neg_log_one_sub_ge (by linarith)
  have hL_le : L ≤ z + z ^ 2 / (2 * (1 - z)) := neg_log_one_sub_le_quad hz0 (by linarith)
  have hh_eq : h z = z * A + L := by unfold h; simp only [A, L]; rw [log_div h1z.ne' hz0.ne']; ring
  have hh_pos : 0 < h z := h_pos hz0 (by linarith)
  have hden_pos : 0 < h z * ((1 - z) * A) := mul_pos hh_pos (mul_pos h1z hA)
  suffices hmain : 0 ≤ L * (1 - (1 - z ^ 2) * A) + z * A * (1 - z * (1 - z) * A) by
    have hrew : (z * A / h z + 1 / ((1 - z) * A) - (1 + z)) * (h z * ((1 - z) * A)) =
        L * (1 - (1 - z ^ 2) * A) + z * A * (1 - z * (1 - z) * A) := by
      field_simp [hh_pos.ne', (mul_pos h1z hA).ne']; rw [hh_eq]; ring
    have hnonneg : 0 ≤ z * A / h z + 1 / ((1 - z) * A) - (1 + z) :=
      nonneg_of_mul_nonneg_left (by linarith) hden_pos
    linarith
  by_cases hcoeff : 0 ≤ 1 - (1 - z ^ 2) * A
  · have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
    have hA_le : A ≤ 1 / (1 - z ^ 2) := by rw [le_div_iff₀ h1z2]; linarith
    have hmul : z * (1 - z) * A ≤ z * (1 - z) / (1 - z ^ 2) := by
      have := mul_le_mul_of_nonneg_left hA_le (show 0 ≤ z * (1 - z) by nlinarith)
      rwa [mul_one_div] at this
    have hfrac : z * (1 - z) / (1 - z ^ 2) ≤ 1 := by rw [div_le_one h1z2]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hL_ge hcoeff, mul_nonneg hz0.le hcoeff,
      mul_nonneg (mul_nonneg hz0.le hA.le) (show 0 ≤ 1 - z * (1 - z) * A by linarith)]
  · have hstep := mul_le_mul_of_nonpos_right hL_le (not_le.mp hcoeff).le
    set r := sqrt (sqrt ((1 - z) / z))
    have hr_pos : 0 < r := sqrt_pos.mpr (sqrt_pos.mpr (div_pos h1z hz0))
    have hr4 : r ^ 4 = (1 - z) / z := by
      have h1 : r ^ 2 = sqrt ((1 - z) / z) := sq_sqrt (sqrt_nonneg _)
      have h2 : (sqrt ((1 - z) / z)) ^ 2 = (1 - z) / z := sq_sqrt (div_nonneg h1z.le hz0.le)
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = (1 - z) / z := by rw [h1, h2]
    have hr_ge1 : 1 ≤ r := by
      by_contra hlt; have : r < 1 := not_le.mp hlt
      have : r ^ 4 < 1 := by nlinarith [show r ^ 2 < 1 by nlinarith]
      linarith [hr4, hratio]
    set w := r - 1
    have hw : 0 ≤ w := by linarith
    have hA_le4w : A ≤ 4 * w := by
      have hA4 : A = 4 * log r := by simp only [A, ← hr4, log_pow]; ring
      linarith [log_le_sub_one_of_pos hr_pos]
    have hrew_q : (z + z ^ 2 / (2 * (1 - z))) * (1 - (1 - z ^ 2) * A) + z * A * (1 - z * (1 - z) * A) =
        z * ((1 + z / (2 * (1 - z))) - (z * (1 - z) / 2) * A - z * (1 - z) * A ^ 2) := by
      field_simp [h1z.ne']; ring
    have hmono_A : (1 + z / (2 * (1 - z))) - (z * (1 - z) / 2) * (4 * w) - z * (1 - z) * (4 * w) ^ 2 ≤
        (1 + z / (2 * (1 - z))) - (z * (1 - z) / 2) * A - z * (1 - z) * A ^ 2 := by
      have : A ^ 2 ≤ (4 * w) ^ 2 := by nlinarith
      nlinarith [show 0 ≤ z * (1 - z) by nlinarith]
    have hz_eq : z = 1 / (1 + r ^ 4) := by
      have : z * (1 + r ^ 4) = 1 := by rw [hr4]; field_simp [hz0.ne']; ring
      field_simp [(by positivity : 1 + r ^ 4 ≠ 0)]; linarith
    have h1z_eq : 1 - z = r ^ 4 / (1 + r ^ 4) := by
      rw [hz_eq]; field_simp [(by positivity : 1 + r ^ 4 ≠ 0)]; ring
    have hpoly_nonneg : 0 ≤ (2 * r ^ 4 + 1) * (1 + r ^ 4) ^ 2 - 2 * r ^ 8 * (2 * w + 16 * w ^ 2) := by
      have hrw : r = 1 + w := by ring
      rw [hrw]
      have hid : (2 * (1 + w) ^ 4 + 1) * (1 + (1 + w) ^ 4) ^ 2 - 2 * (1 + w) ^ 8 * (2 * w + 16 * w ^ 2) =
          208 * w ^ 2 * (1 - w ^ 3 / 2) ^ 2 + 340 * w ^ 3 * (1 - 7 * w ^ 3 / 10) ^ 2 +
          210 * w ^ 4 * (1 - 2 * w ^ 3 / 3) ^ 2 + 12 + 76 * w + 24 * w ^ 2 + 28 * w ^ 3 + 14 * w ^ 4 +
          15 * w ^ 8 + (67 / 5 : ℝ) * w ^ 9 + (20 / 3 : ℝ) * w ^ 10 + 24 * w ^ 11 + 2 * w ^ 12 := by ring
      rw [hid]; positivity
    have hval_pos : 0 ≤ (1 + z / (2 * (1 - z))) - (z * (1 - z) / 2) * (4 * w) - z * (1 - z) * (4 * w) ^ 2 := by
      rw [h1z_eq, hz_eq]
      have hrew2 : (1 + (1 / (1 + r ^ 4)) / (2 * (r ^ 4 / (1 + r ^ 4)))) -
            ((1 / (1 + r ^ 4)) * (r ^ 4 / (1 + r ^ 4)) / 2) * (4 * w) -
            (1 / (1 + r ^ 4)) * (r ^ 4 / (1 + r ^ 4)) * (4 * w) ^ 2 =
          ((2 * r ^ 4 + 1) * (1 + r ^ 4) ^ 2 - 2 * r ^ 8 * (2 * w + 16 * w ^ 2)) /
            (2 * r ^ 4 * (1 + r ^ 4) ^ 2) := by
        field_simp [(by positivity : r ^ 4 ≠ 0), (by positivity : 1 + r ^ 4 ≠ 0)]; ring
      rw [hrew2]; exact div_nonneg hpoly_nonneg (by positivity)
    nlinarith

noncomputable def pxFn (x y : ℝ) : ℝ := -(1 - y) * (1 + (49 / 100 : ℝ) * y * (2 * x - 1))
noncomputable def pyFn (x y : ℝ) : ℝ := -(1 - x) * (1 + (49 / 100 : ℝ) * x * (2 * y - 1))
noncomputable def pxyFn (x y : ℝ) : ℝ := 1 + (49 / 100 : ℝ) * (1 - 2 * x) * (1 - 2 * y)
noncomputable def hpFn (z : ℝ) : ℝ := log ((1 - z) / z)
noncomputable def dLxFn (x y : ℝ) : ℝ := (hpFn (pfn x y) / h (pfn x y)) * pxFn x y

lemma hd_hFn {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : HasDerivAt h (hpFn z) z := by
  have h1z : 0 < 1 - z := by linarith
  have h1m := (hasDerivAt_id z).const_sub 1
  have hd := ((hasDerivAt_id z).neg.mul (hasDerivAt_log hz0.ne')).sub (h1m.mul (h1m.log h1z.ne'))
  exact hd.congr_deriv (by simp only [hpFn, id, Pi.neg_apply]; rw [log_div h1z.ne' hz0.ne']; field_simp [hz0.ne', h1z.ne']; ring)

lemma hd_hpFn {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : HasDerivAt hpFn (-1 / (z * (1 - z))) z := by
  have h1z : 0 < 1 - z := by linarith
  have h1 := ((hasDerivAt_id z).const_sub 1).log h1z.ne'
  have h2 : HasDerivAt (fun r : ℝ => log r) (1 / z) z := by simpa [one_div] using hasDerivAt_log hz0.ne'
  have hsub := h1.sub h2
  have hsub' := hsub.congr_deriv (by
    change -1 / (1 - z) - 1 / z = -1 / (z * (1 - z))
    rw [div_sub_div _ _ h1z.ne' hz0.ne', div_eq_div_iff (mul_ne_zero h1z.ne' hz0.ne') (mul_ne_zero hz0.ne' h1z.ne')]; ring)
  exact hsub'.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hz0 hz1] with r hr
    dsimp only [Pi.sub_apply, id, hpFn]
    exact log_div (show 1 - r ≠ 0 by linarith [hr.2]) hr.1.ne')

lemma hd_pxFn (x y : ℝ) : HasDerivAt (fun r => pfn r y) (pxFn x y) x := by
  have hfun : (fun r => pfn r y) = fun r => (1 - r) * (1 - y) + (49 / 100 : ℝ) * y * (1 - y) * (r - r ^ 2) := by
    funext r; unfold pfn f; ring
  rw [hfun]
  have hd := (((hasDerivAt_id x).const_sub 1).mul_const (1 - y)).add
    (((hasDerivAt_id x).sub (by simpa using hasDerivAt_pow 2 x)).const_mul ((49 / 100 : ℝ) * y * (1 - y)))
  have hv : -(1 : ℝ) * (1 - y) + (49 / 100 : ℝ) * y * (1 - y) * (1 - 2 * x) = pxFn x y := by
    simp only [pxFn]; ring
  rw [hv] at hd; exact hd

lemma hd_pyFn (x y : ℝ) : HasDerivAt (fun r => pfn x r) (pyFn x y) y := by
  have : (fun r => pfn x r) = fun r => pfn r x := funext fun r => by unfold pfn f; ring
  rw [this]; exact hd_pxFn y x

lemma hd_px_yFn (x y : ℝ) : HasDerivAt (fun r => pxFn x r) (pxyFn x y) y := by
  have hfun : (fun r => pxFn x r) = fun r => -(1 - r) - (49 / 100 : ℝ) * (2 * x - 1) * (r - r ^ 2) := by
    funext r; simp only [pxFn]; ring
  rw [hfun]
  have hd := ((hasDerivAt_id y).const_sub 1).neg.sub
    (((hasDerivAt_id y).sub (by simpa using hasDerivAt_pow 2 y)).const_mul ((49 / 100 : ℝ) * (2 * x - 1)))
  have hv : -(-1 : ℝ) - (49 / 100 : ℝ) * (2 * x - 1) * (1 - 2 * y) = pxyFn x y := by
    simp only [pxyFn]; ring
  rw [hv] at hd; exact hd

lemma dLxFn_antitone {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    AntitoneOn (fun y => dLxFn x y) (Set.Ioo 0 1) := by
  have hd_dLx : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => dLxFn x r)
        ((hpFn (pfn x y) / h (pfn x y)) * pxyFn x y +
         (((-1 / (pfn x y * (1 - pfn x y))) * h (pfn x y) - hpFn (pfn x y) ^ 2) /
           h (pfn x y) ^ 2) * (pxFn x y * pyFn x y)) y := by
    intro y hy
    have hpb := pfn_pos_lt_one hx0 hx1 hy.1 hy.2
    have hq := ((hd_hpFn hpb.1 hpb.2).comp y (hd_pyFn x y)).div
      ((hd_hFn hpb.1 hpb.2).comp y (hd_pyFn x y)) (h_pos hpb.1 hpb.2).ne'
    have htot := hq.mul (hd_px_yFn x y)
    exact htot.congr_deriv (by simp only [Function.comp_apply, Pi.div_apply]; ring)
  apply antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
  · exact fun y hy => (hd_dLx y hy).continuousAt.continuousWithinAt
  · exact fun y hy => (hd_dLx y (interior_subset hy)).differentiableAt.differentiableWithinAt
  · intro y hy
    have hy' : y ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hy
    rw [(hd_dLx y hy').deriv]
    set z := pfn x y
    have hz := pfn_pos_lt_one hx0 hx1 hy'.1 hy'.2
    have hhz := h_pos hz.1 hz.2
    have h1z : 0 < 1 - z := by linarith [hz.2]
    have hpx_neg : pxFn x y < 0 := by
      simp only [pxFn]; have := (by linarith [hy'.2] : 0 < 1 - y)
      have : 0 < 1 + (49 / 100 : ℝ) * y * (2 * x - 1) := by nlinarith [hy'.1, hy'.2, hx0, hx1]
      nlinarith
    have hpy_neg : pyFn x y < 0 := by
      simp only [pyFn]; have := (by linarith [hx1] : 0 < 1 - x)
      have : 0 < 1 + (49 / 100 : ℝ) * x * (2 * y - 1) := by nlinarith [hy'.1, hy'.2, hx0, hx1]
      nlinarith
    have hpxpy := mul_pos_of_neg_of_neg hpx_neg hpy_neg
    have hpxy_pos : 0 < pxyFn x y := by simp only [pxyFn]; nlinarith [hx0, hx1, hy'.1, hy'.2]
    by_cases hzhalf : 1 / 2 ≤ z
    · have hhp_le : hpFn z ≤ 0 := log_nonpos (div_nonneg h1z.le hz.1.le) (by rw [div_le_one hz.1]; linarith)
      have ht1 := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hhp_le hhz.le) hpxy_pos.le
      have hnum : (-1 / (z * (1 - z))) * h z - hpFn z ^ 2 ≤ 0 := by
        have := div_pos hhz (mul_pos hz.1 h1z)
        have := sq_nonneg (hpFn z)
        have : (-1 / (z * (1 - z))) * h z = -(h z / (z * (1 - z))) := by ring
        linarith
      change hpFn z / h z * pxyFn x y + ((-1 / (z * (1 - z))) * h z - hpFn z ^ 2) / h z ^ 2 * (pxFn x y * pyFn x y) ≤ 0
      linarith [mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg (h z))) hpxpy.le]
    · have hzhalf' : z < 1 / 2 := not_le.mp hzhalf
      have hhp_pos : 0 < hpFn z := log_pos (by rw [one_lt_div hz.1]; linarith)
      have hbr1 : z * pxyFn x y ≤ (1 + z) * (pxFn x y * pyFn x y) := by
        have hp_poly := poly_bridge_ineq1 hx0.le hx1.le hy'.1.le hy'.2.le
        have h1x : 0 < 1 - x := by linarith [hx1]
        have h1y : 0 < 1 - y := by linarith [hy'.2]
        have hz_ge : (1 - x) * (1 - y) ≤ z := by
          simp only [z, pfn_eq]; have : 0 ≤ (49 / 100 : ℝ) * x * y := by nlinarith [hx0, hy'.1]
          nlinarith [mul_pos h1x h1y]
        have hden_pos : 0 < (1 + (49 / 100 : ℝ) * y * (2 * x - 1)) * (1 + (49 / 100 : ℝ) * x * (2 * y - 1)) :=
          mul_pos (by nlinarith [hy'.1, hy'.2, hx0, hx1]) (by nlinarith [hy'.1, hy'.2, hx0, hx1])
        have hstep : (1 + (49 / 100 : ℝ) * x * y) * pxyFn x y ≤
            (1 + z) * ((1 + (49 / 100 : ℝ) * y * (2 * x - 1)) * (1 + (49 / 100 : ℝ) * x * (2 * y - 1))) := by
          simp only [pxyFn]; nlinarith
        have hmul := mul_le_mul_of_nonneg_left hstep (mul_pos h1x h1y).le
        have hl : (1 - x) * (1 - y) * ((1 + (49 / 100 : ℝ) * x * y) * pxyFn x y) = z * pxyFn x y := by simp only [z, pfn_eq]; ring
        have hr : (1 - x) * (1 - y) * ((1 + z) * ((1 + (49 / 100 : ℝ) * y * (2 * x - 1)) *
            (1 + (49 / 100 : ℝ) * x * (2 * y - 1)))) = (1 + z) * (pxFn x y * pyFn x y) := by simp only [pxFn, pyFn]; ring
        linarith
      have hcomb := mul_le_mul_of_nonneg_right (entropy_bridge_ineq1 hz.1 hzhalf') hpxpy.le
      have hfin := mul_le_mul_of_nonneg_left (le_trans hbr1 hcomb) (div_pos hhp_pos (mul_pos hz.1 hhz)).le
      have hzne : z ≠ 0 := hz.1.ne'; have h1zne : 1 - z ≠ 0 := h1z.ne'
      have hhzne : h z ≠ 0 := hhz.ne'; have hhpne : hpFn z ≠ 0 := hhp_pos.ne'
      have hl : hpFn z / (z * h z) * (z * pxyFn x y) = hpFn z / h z * pxyFn x y := by field_simp
      have hr_c : hpFn z / (z * h z) * (z * hpFn z / h z + 1 / ((1 - z) * hpFn z)) =
          -((-1 / (z * (1 - z))) * h z - hpFn z ^ 2) / h z ^ 2 := by field_simp; ring
      have hr : hpFn z / (z * h z) * ((z * hpFn z / h z + 1 / ((1 - z) * hpFn z)) * (pxFn x y * pyFn x y)) =
          -(((-1 / (z * (1 - z))) * h z - hpFn z ^ 2) / h z ^ 2 * (pxFn x y * pyFn x y)) := by rw [← mul_assoc, hr_c]; ring
      change hpFn z / (z * h z) * (z * pxyFn x y) ≤ hpFn z / (z * h z) * ((z * hpFn z / h z + 1 / ((1 - z) * hpFn z)) * (pxFn x y * pyFn x y)) at hfin
      rw [hl, hr] at hfin
      change hpFn z / h z * pxyFn x y + ((-1 / (z * (1 - z))) * h z - hpFn z ^ 2) / h z ^ 2 * (pxFn x y * pyFn x y) ≤ 0
      linarith

lemma ineq1_log_submod {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    gfn s * gfn t ≤ h (pfn s t) := by
  rcases hs0.eq_or_lt with rfl | hs0'; · simp [gfn, pfn, f, h_one]; exact h_nonneg (by linarith) (by linarith)
  rcases hs1.eq_or_lt with rfl | hs1'; · simp [gfn, pfn, f, h_zero]
  rcases ht0.eq_or_lt with rfl | ht0'; · simp [gfn, pfn, f, h_one]; exact h_nonneg (by linarith) (by linarith)
  rcases ht1.eq_or_lt with rfl | ht1'; · simp [gfn, pfn, f, h_zero]
  have hsym : ∀ a b : ℝ, pfn a b = pfn b a := fun a b => by unfold pfn f; ring
  suffices hmain : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      log (h (pfn a a)) + log (h (pfn b b)) ≤ 2 * log (h (pfn a b)) by
    have hlog : log (h (pfn s s)) + log (h (pfn t t)) ≤ 2 * log (h (pfn s t)) := by
      rcases le_total s t with hst | hts
      · exact hmain s t hs0' hst ht1'
      · rw [add_comm, hsym s t]; exact hmain t s ht0' hts hs1'
    have hps := pfn_pos_lt_one hs0' hs1' hs0' hs1'
    have hpt := pfn_pos_lt_one ht0' ht1' ht0' ht1'
    have hpst := pfn_pos_lt_one hs0' hs1' ht0' ht1'
    have hhs := h_pos hps.1 hps.2; have hht := h_pos hpt.1 hpt.2; have hhst := h_pos hpst.1 hpst.2
    have hexp : h (pfn s s) * h (pfn t t) ≤ h (pfn s t) ^ 2 := by
      have := exp_le_exp.mpr hlog
      rw [exp_add, exp_log hhs, exp_log hht] at this
      have : exp (2 * log (h (pfn s t))) = h (pfn s t) ^ 2 := by
        rw [show 2 * log (h (pfn s t)) = log (h (pfn s t)) + log (h (pfn s t)) by ring,
            exp_add, exp_log hhst]; ring
      linarith
    unfold gfn; rw [← sqrt_mul hhs.le]; exact sqrt_le_iff.mpr ⟨hhst.le, hexp⟩
  intro a b ha hab hb
  let L : ℝ → ℝ → ℝ := fun x y => log (h (pfn x y))
  have hd : ∀ x ∈ Set.Icc a b, HasDerivAt (fun r => L r b - L r a) (dLxFn x b - dLxFn x a) x := fun x hx => by
    have hx0 := lt_of_lt_of_le ha hx.1; have hx1 := lt_of_le_of_lt hx.2 hb
    have hpb := pfn_pos_lt_one hx0 hx1 (lt_of_lt_of_le ha hab) hb
    have hpa := pfn_pos_lt_one hx0 hx1 ha (lt_of_le_of_lt hab hb)
    have h1 : HasDerivAt (fun r => L r b) (dLxFn x b) x := by
      have hlog := (by simpa [Function.comp_def] using (hd_hFn hpb.1 hpb.2).comp x (hd_pxFn x b) :
        HasDerivAt (fun r => h (pfn r b)) (hpFn (pfn x b) * pxFn x b) x).log (h_pos hpb.1 hpb.2).ne'
      have hv : hpFn (pfn x b) * pxFn x b / h (pfn x b) = dLxFn x b := by simp only [dLxFn]; ring
      rw [hv] at hlog; exact hlog
    have h2 : HasDerivAt (fun r => L r a) (dLxFn x a) x := by
      have hlog := (by simpa [Function.comp_def] using (hd_hFn hpa.1 hpa.2).comp x (hd_pxFn x a) :
        HasDerivAt (fun r => h (pfn r a)) (hpFn (pfn x a) * pxFn x a) x).log (h_pos hpa.1 hpa.2).ne'
      have hv : hpFn (pfn x a) * pxFn x a / h (pfn x a) = dLxFn x a := by simp only [dLxFn]; ring
      rw [hv] at hlog; exact hlog
    exact h1.sub h2
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      linarith [dLxFn_antitone (lt_of_lt_of_le ha hx'.1) (lt_of_le_of_lt hx'.2 hb)
        ⟨ha, lt_of_le_of_lt hab hb⟩ ⟨lt_of_lt_of_le ha hab, hb⟩ hab])
  have hba := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hLsym : L b a = L a b := by simp only [L, hsym b a]
  linarith

-- ============================================================================
-- SECTION 3: Fixed-point `expNeg`, constants, `Gfn`, & analytical boundaries
-- ============================================================================

def SC : ℤ := 1000000000
def fdiv (a b : ℤ) : ℤ := Int.ediv a b
def cdiv (a b : ℤ) : ℤ := -Int.ediv (-a) b

lemma SC_pos : (0 : ℝ) < (SC : ℝ) := by norm_num [SC]
lemma SC_pos_int : (0 : ℤ) < SC := by decide

lemma fdiv_le_div {a b : ℤ} (hb : 0 < b) : ((fdiv a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (Int.cast_pos.mpr hb)]
  exact_mod_cast Int.ediv_mul_le a (Int.ne_of_gt hb)

lemma div_le_cdiv {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) := by
  rw [div_le_iff₀ (Int.cast_pos.mpr hb)]
  have h1 : Int.ediv (-a) b * b ≤ -a := Int.ediv_mul_le (-a) (Int.ne_of_gt hb)
  have h2 : a ≤ (-Int.ediv (-a) b) * b := by linarith
  exact_mod_cast h2

lemma expNeg_poly5_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 - u ^ 6 / 600 ≤ exp (-u)) ∧
    (exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 600) := by
  have habs : |(-u)| ≤ 1 := by rw [abs_neg, abs_of_nonneg hu0]; exact hu1
  have h := @exp_bound (-u) habs 6 (by decide)
  have hsum : ∑ m ∈ range 6, (-u) ^ m / (Nat.factorial m : ℝ) =
      1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 := by
    simp [sum_range_succ, Nat.factorial]; ring
  have hconst : (Nat.succ 6 : ℝ) / ((Nat.factorial 6 : ℝ) * 6) ≤ 1 / 600 := by
    simp [Nat.factorial]; norm_num
  have hpow : |(-u)| ^ 6 = u ^ 6 := by rw [abs_neg, abs_of_nonneg hu0]
  have hrem : |exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120)| ≤ u ^ 6 / 600 := by
    rw [hsum, hpow] at h
    exact le_trans h (by nlinarith [pow_nonneg hu0 6])
  rw [abs_sub_le_iff] at hrem
  exact ⟨by linarith, by linarith⟩

def expNegSmallLo (t : ℤ) : ℤ :=
  let p2Lo := fdiv (t * t) SC; let p2Hi := cdiv (t * t) SC
  let p3Hi := cdiv (p2Hi * t) SC
  let p4Lo := fdiv (p2Lo * p2Lo) SC
  let p5Hi := cdiv (p3Hi * p2Hi) SC
  let p6Hi := cdiv (p3Hi * p3Hi) SC
  let res := SC - t + fdiv p2Lo 2 - cdiv p3Hi 6 + fdiv p4Lo 24 - cdiv p5Hi 120 - cdiv p6Hi 600
  if res < 0 then 0 else res

def expNegSmallHi (t : ℤ) : ℤ :=
  let p2Lo := fdiv (t * t) SC; let p2Hi := cdiv (t * t) SC
  let p3Lo := fdiv (p2Lo * t) SC; let p3Hi := cdiv (p2Hi * t) SC
  let p4Hi := cdiv (p2Hi * p2Hi) SC
  let p5Lo := fdiv (p3Lo * p2Lo) SC
  let p6Hi := cdiv (p3Hi * p3Hi) SC
  let res := SC - t + cdiv p2Hi 2 - fdiv p3Lo 6 + cdiv p4Hi 24 - fdiv p5Lo 120 + cdiv p6Hi 600
  if res > SC then SC else res

def iterSqLo : Nat → Int → Int
  | 0, x => x
  | k + 1, x => iterSqLo k (fdiv (x * x) SC)

def iterSqHi : Nat → Int → Int
  | 0, x => x
  | k + 1, x => iterSqHi k (cdiv (x * x) SC)

def expNegLo (u : ℤ) : ℤ := iterSqLo 8 (expNegSmallLo (cdiv u 256))
def expNegHi (u : ℤ) : ℤ := iterSqHi 8 (expNegSmallHi (fdiv u 256))

lemma expNegSmallLo_nonneg (t : ℤ) : 0 ≤ expNegSmallLo t := by
  unfold expNegSmallLo; dsimp only; split_ifs <;> omega

lemma expNegSmallHi_le_SC (t : ℤ) : expNegSmallHi t ≤ SC := by
  unfold expNegSmallHi; dsimp only; split_ifs <;> omega

lemma fdiv_mul_div_le {a b c : ℤ} (hc : 0 < c) :
    ((fdiv (a * b) c : ℤ) : ℝ) / SC ≤ ((a : ℝ) / c) * ((b : ℝ) / SC) := by
  have hd := fdiv_le_div (a := a * b) hc
  push_cast at hd; rw [div_le_iff₀ SC_pos]
  have : ((a : ℝ) / c) * ((b : ℝ) / SC) * SC = (a : ℝ) * b / c := by field_simp [SC_pos.ne']
  linarith

lemma div_mul_le_cdiv {a b c : ℤ} (hc : 0 < c) :
    ((a : ℝ) / c) * ((b : ℝ) / SC) ≤ ((cdiv (a * b) c : ℤ) : ℝ) / SC := by
  have hd := div_le_cdiv (a := a * b) hc
  push_cast at hd; rw [le_div_iff₀ SC_pos]
  have : ((a : ℝ) / c) * ((b : ℝ) / SC) * SC = (a : ℝ) * b / c := by field_simp [SC_pos.ne']
  linarith

lemma le_sqrt_of_sq_int {g a b : ℤ} (hg : 0 ≤ g) (hsq : g * g ≤ a * b)
    (ha : 0 ≤ (a : ℝ) / SC) (hb : 0 ≤ (b : ℝ) / SC) :
    (g : ℝ) / SC ≤ sqrt (((a : ℝ) / SC) * ((b : ℝ) / SC)) := by
  rw [le_sqrt (div_nonneg (by exact_mod_cast hg) SC_pos.le) (mul_nonneg ha hb)]
  have hR : (g : ℝ) * g ≤ (a : ℝ) * b := by exact_mod_cast hsq
  rw [div_pow, div_mul_div_comm, ← sq, div_le_div_iff_of_pos_right (sq_pos_of_pos SC_pos), sq]; exact hR

lemma stepLo_mul {a b : ℤ} {x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : (a : ℝ) / SC ≤ x) (hby : (b : ℝ) / SC ≤ y) :
    0 ≤ fdiv (a * b) SC ∧ ((fdiv (a * b) SC : ℤ) : ℝ) / SC ≤ x * y :=
  ⟨Int.ediv_nonneg (mul_nonneg ha hb) SC_pos_int.le,
   le_trans (fdiv_mul_div_le SC_pos_int)
     (mul_le_mul hax hby (div_nonneg (by exact_mod_cast hb) SC_pos.le) (le_trans (div_nonneg (by exact_mod_cast ha) SC_pos.le) hax))⟩

lemma stepHi_mul {a b : ℤ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hax : x ≤ (a : ℝ) / SC) (hby : y ≤ (b : ℝ) / SC) :
    0 ≤ cdiv (a * b) SC ∧ x * y ≤ ((cdiv (a * b) SC : ℤ) : ℝ) / SC := by
  have h2 := div_mul_le_cdiv (a := a) (b := b) SC_pos_int
  have hxy := mul_le_mul hax hby hy (le_trans hx hax)
  have hnn : (0 : ℝ) ≤ (cdiv (a * b) SC : ℤ) := by
    have : (0 : ℝ) ≤ ((cdiv (a * b) SC : ℤ) : ℝ) / SC := le_trans (mul_nonneg hx hy) (le_trans hxy h2)
    rw [div_nonneg_iff] at this; rcases this with ⟨h, _⟩ | ⟨_, h⟩; exact h; linarith [SC_pos]
  exact ⟨by exact_mod_cast hnn, le_trans hxy h2⟩

lemma fdiv_const_le {a b : ℤ} {x : ℝ} (hb : 0 < b) (h : (a : ℝ) / SC ≤ x) :
    ((fdiv a b : ℤ) : ℝ) / SC ≤ x / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hd := fdiv_le_div (a := a) hb
  have h1 : ((fdiv a b : ℤ) : ℝ) / SC ≤ ((a : ℝ) / SC) / (b : ℝ) := by
    rw [div_right_comm]; exact div_le_div_of_nonneg_right hd SC_pos.le
  exact le_trans h1 (div_le_div_of_nonneg_right h hbR.le)

lemma div_cdiv_const {a b : ℤ} {x : ℝ} (hb : 0 < b) (h : x ≤ (a : ℝ) / SC) :
    x / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) / SC := by
  have hbR : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  have hd := div_le_cdiv (a := a) hb
  have h1 : ((a : ℝ) / SC) / (b : ℝ) ≤ ((cdiv a b : ℤ) : ℝ) / SC := by
    rw [div_right_comm]; exact div_le_div_of_nonneg_right hd SC_pos.le
  exact le_trans (div_le_div_of_nonneg_right h hbR.le) h1

lemma expNegSmallLo_sound {t : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ SC) :
    ((expNegSmallLo t : ℤ) : ℝ) / SC ≤ exp (-((t : ℝ) / SC)) := by
  set u : ℝ := (t : ℝ) / SC
  have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast ht0) SC_pos.le
  have hu1 : u ≤ 1 := (div_le_one SC_pos).mpr (by exact_mod_cast ht1)
  unfold expNegSmallLo; dsimp only
  split_ifs with hneg
  · simp; exact (exp_pos _).le
  · set p2Lo := fdiv (t * t) SC; set p2Hi := cdiv (t * t) SC
    set p3Hi := cdiv (p2Hi * t) SC; set p4Lo := fdiv (p2Lo * p2Lo) SC
    set p5Hi := cdiv (p3Hi * p2Hi) SC; set p6Hi := cdiv (p3Hi * p3Hi) SC
    have h2l := stepLo_mul ht0 ht0 (le_refl u) (le_refl u)
    have h2h := stepHi_mul hu0 hu0 (le_refl u) (le_refl u)
    have h2l' : (p2Lo : ℝ) / SC ≤ u ^ 2 := by simpa [sq] using h2l.2
    have h2h' : u ^ 2 ≤ (p2Hi : ℝ) / SC := by simpa [sq] using h2h.2
    have h3h := stepHi_mul (pow_nonneg hu0 2) hu0 h2h' (le_refl u)
    have h3h' : u ^ 3 ≤ (p3Hi : ℝ) / SC := by simpa [pow_succ] using h3h.2
    have h4l := stepLo_mul h2l.1 h2l.1 h2l' h2l'
    have h4l' : (p4Lo : ℝ) / SC ≤ u ^ 4 := by rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; exact h4l.2
    have h5h := stepHi_mul (pow_nonneg hu0 3) (pow_nonneg hu0 2) h3h' h2h'
    have h5h' : u ^ 5 ≤ (p5Hi : ℝ) / SC := by rw [show u ^ 5 = u ^ 3 * u ^ 2 by ring]; exact h5h.2
    have h6h := stepHi_mul (pow_nonneg hu0 3) (pow_nonneg hu0 3) h3h' h3h'
    have h6h' : u ^ 6 ≤ (p6Hi : ℝ) / SC := by rw [show u ^ 6 = u ^ 3 * u ^ 3 by ring]; exact h6h.2
    have d2 := fdiv_const_le (b := 2) (by decide) h2l'
    have d3 := div_cdiv_const (b := 6) (by decide) h3h'
    have d4 := fdiv_const_le (b := 24) (by decide) h4l'
    have d5 := div_cdiv_const (b := 120) (by decide) h5h'
    have d6 := div_cdiv_const (b := 600) (by decide) h6h'
    have hcomb : ((SC - t + fdiv p2Lo 2 - cdiv p3Hi 6 + fdiv p4Lo 24 - cdiv p5Hi 120 - cdiv p6Hi 600 : ℤ) : ℝ) / SC ≤
        1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 - u ^ 6 / 600 := by
      push_cast; simp only [add_div, sub_div, div_self SC_pos.ne', u] at d2 d3 d4 d5 d6 ⊢
      norm_num at d2 d3 d4 d5 d6 ⊢; linarith
    exact le_trans hcomb (expNeg_poly5_bounds hu0 hu1).1

lemma expNegSmallHi_sound {t : ℤ} (ht0 : 0 ≤ t) (ht1 : t ≤ SC) :
    exp (-((t : ℝ) / SC)) ≤ ((expNegSmallHi t : ℤ) : ℝ) / SC := by
  set u : ℝ := (t : ℝ) / SC
  have hu0 : 0 ≤ u := div_nonneg (by exact_mod_cast ht0) SC_pos.le
  have hu1 : u ≤ 1 := (div_le_one SC_pos).mpr (by exact_mod_cast ht1)
  unfold expNegSmallHi; dsimp only
  split_ifs with hgt
  · rw [div_self SC_pos.ne', exp_le_one_iff]; linarith
  · set p2Lo := fdiv (t * t) SC; set p2Hi := cdiv (t * t) SC
    set p3Lo := fdiv (p2Lo * t) SC; set p3Hi := cdiv (p2Hi * t) SC
    set p4Hi := cdiv (p2Hi * p2Hi) SC; set p5Lo := fdiv (p3Lo * p2Lo) SC
    set p6Hi := cdiv (p3Hi * p3Hi) SC
    have h2l := stepLo_mul ht0 ht0 (le_refl u) (le_refl u)
    have h2h := stepHi_mul hu0 hu0 (le_refl u) (le_refl u)
    have h2l' : (p2Lo : ℝ) / SC ≤ u ^ 2 := by simpa [sq] using h2l.2
    have h2h' : u ^ 2 ≤ (p2Hi : ℝ) / SC := by simpa [sq] using h2h.2
    have h3l := stepLo_mul h2l.1 ht0 h2l' (le_refl u)
    have h3h := stepHi_mul (pow_nonneg hu0 2) hu0 h2h' (le_refl u)
    have h3l' : (p3Lo : ℝ) / SC ≤ u ^ 3 := by simpa [pow_succ] using h3l.2
    have h3h' : u ^ 3 ≤ (p3Hi : ℝ) / SC := by simpa [pow_succ] using h3h.2
    have h4h := stepHi_mul (pow_nonneg hu0 2) (pow_nonneg hu0 2) h2h' h2h'
    have h4h' : u ^ 4 ≤ (p4Hi : ℝ) / SC := by rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; exact h4h.2
    have h5l := stepLo_mul h3l.1 h2l.1 h3l' h2l'
    have h5l' : (p5Lo : ℝ) / SC ≤ u ^ 5 := by rw [show u ^ 5 = u ^ 3 * u ^ 2 by ring]; exact h5l.2
    have h6h := stepHi_mul (pow_nonneg hu0 3) (pow_nonneg hu0 3) h3h' h3h'
    have h6h' : u ^ 6 ≤ (p6Hi : ℝ) / SC := by rw [show u ^ 6 = u ^ 3 * u ^ 3 by ring]; exact h6h.2
    have d2 := div_cdiv_const (b := 2) (by decide) h2h'
    have d3 := fdiv_const_le (b := 6) (by decide) h3l'
    have d4 := div_cdiv_const (b := 24) (by decide) h4h'
    have d5 := fdiv_const_le (b := 120) (by decide) h5l'
    have d6 := div_cdiv_const (b := 600) (by decide) h6h'
    have hcomb : 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 600 ≤
        ((SC - t + cdiv p2Hi 2 - fdiv p3Lo 6 + cdiv p4Hi 24 - fdiv p5Lo 120 + cdiv p6Hi 600 : ℤ) : ℝ) / SC := by
      push_cast; simp only [add_div, sub_div, div_self SC_pos.ne', u] at d2 d3 d4 d5 d6 ⊢
      norm_num at d2 d3 d4 d5 d6 ⊢; linarith
    exact le_trans (expNeg_poly5_bounds hu0 hu1).2 hcomb

lemma iterSqLo_sound : ∀ (k : ℕ) {a : ℤ} {y : ℝ}, 0 ≤ a → (a : ℝ) / SC ≤ y →
    0 ≤ iterSqLo k a ∧ ((iterSqLo k a : ℤ) : ℝ) / SC ≤ y ^ (2 ^ k)
  | 0, a, y, ha, h => ⟨ha, by simp [iterSqLo, h]⟩
  | k + 1, a, y, ha, h => by
    have hsq := stepLo_mul ha ha h h
    have ih := iterSqLo_sound k (y := y ^ 2) hsq.1 (by rw [sq]; exact hsq.2)
    refine ⟨ih.1, ?_⟩
    have hpow : (y ^ 2) ^ (2 ^ k) = y ^ (2 ^ (k + 1)) := by rw [← pow_mul, Nat.pow_succ, Nat.mul_comm]
    rw [iterSqLo, ← hpow]; exact ih.2

lemma iterSqHi_sound : ∀ (k : ℕ) {a : ℤ} {y : ℝ}, 0 ≤ y → y ≤ (a : ℝ) / SC →
    y ^ (2 ^ k) ≤ ((iterSqHi k a : ℤ) : ℝ) / SC
  | 0, a, y, _, h => by simp [iterSqHi, h]
  | k + 1, a, y, hy, h => by
    have hsq := stepHi_mul hy hy h h
    have ih := iterSqHi_sound k (sq_nonneg y) (by rw [sq]; exact hsq.2)
    have hpow : (y ^ 2) ^ (2 ^ k) = y ^ (2 ^ (k + 1)) := by rw [← pow_mul, Nat.pow_succ, Nat.mul_comm]
    rw [iterSqHi, ← hpow]; exact ih

lemma cdiv_sq_le_SC {x : ℤ} (hx0 : 0 ≤ x) (hx1 : x ≤ SC) :
    0 ≤ cdiv (x * x) SC ∧ cdiv (x * x) SC ≤ SC := by
  have hxR0 : (0 : ℝ) ≤ (x : ℝ) / SC := div_nonneg (by exact_mod_cast hx0) SC_pos.le
  have hstep := stepHi_mul hxR0 hxR0 (le_refl _) (le_refl _)
  refine ⟨hstep.1, ?_⟩
  simp only [cdiv]
  have hneg : -(SC * SC) ≤ -(x * x) := by nlinarith
  have hdiv := Int.ediv_le_ediv SC_pos_int hneg
  have heq : -(SC * SC) / SC = -SC := by decide
  rw [heq] at hdiv; change -(-(x * x) / SC) ≤ SC; linarith

lemma iterSqHi_le_SC : ∀ (k : ℕ) {a : ℤ}, 0 ≤ a → a ≤ SC → iterSqHi k a ≤ SC
  | 0, _, _, h => h
  | k + 1, _, h0, h1 =>
    have hsq := cdiv_sq_le_SC h0 h1
    iterSqHi_le_SC k hsq.1 hsq.2

lemma expNegHi_le_SC' {u : ℤ} (hu0 : 0 ≤ u) (hu1 : u ≤ 256 * SC) : expNegHi u ≤ SC := by
  unfold expNegHi
  have ht0 : 0 ≤ fdiv u 256 := Int.ediv_nonneg hu0 (by decide)
  have ht1 : fdiv u 256 ≤ SC := by
    have := fdiv_le_div (a := u) (b := 256) (by decide)
    have huR : (u : ℝ) / 256 ≤ SC := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hu1
    exact_mod_cast le_trans this huR
  have hbase_le := expNegSmallHi_le_SC (fdiv u 256)
  have hbase_nn : 0 ≤ expNegSmallHi (fdiv u 256) := by
    have hs := expNegSmallHi_sound ht0 ht1
    have hp : (0 : ℝ) ≤ (expNegSmallHi (fdiv u 256) : ℝ) / SC := le_trans (exp_pos _).le hs
    rw [div_nonneg_iff] at hp
    rcases hp with ⟨h, _⟩ | ⟨_, h⟩
    · exact_mod_cast h
    · linarith [SC_pos]
  exact iterSqHi_le_SC 8 hbase_nn hbase_le

lemma expNegLo_sound {u : ℤ} (hu0 : 0 ≤ u) (hu1 : u ≤ 256 * SC) :
    ((expNegLo u : ℤ) : ℝ) / SC ≤ exp (-((u : ℝ) / SC)) := by
  unfold expNegLo
  set t := cdiv u 256
  have ht0 : 0 ≤ t := by
    have h := le_trans (div_nonneg (by exact_mod_cast hu0) (by norm_num : (0 : ℝ) ≤ 256)) (div_le_cdiv (a := u) (b := 256) (by decide))
    exact_mod_cast h
  have ht1 : t ≤ SC := by
    simp only [t, cdiv]
    have hneg : -(256 * SC) ≤ -u := by linarith
    have hdiv := Int.ediv_le_ediv (by decide : (0 : ℤ) < 256) hneg
    have heq : -(256 * SC) / 256 = -SC := by decide
    rw [heq] at hdiv; change -(-u / 256) ≤ SC; linarith
  have ht_ge : (u : ℝ) / (256 * SC) ≤ (t : ℝ) / SC := by
    have h1 := div_le_cdiv (a := u) (b := 256) (by decide)
    push_cast at h1
    have h2 : (u : ℝ) ≤ (t : ℝ) * 256 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 256)).mp h1
    rw [div_le_div_iff₀ (mul_pos (by norm_num) SC_pos) SC_pos]; nlinarith [SC_pos]
  have hbase : (expNegSmallLo t : ℝ) / SC ≤ exp (-((u : ℝ) / (256 * SC))) :=
    le_trans (expNegSmallLo_sound ht0 ht1) (exp_le_exp.mpr (by linarith))
  have hpow : (exp (-((u : ℝ) / (256 * SC)))) ^ (2 ^ 8 : ℕ) = exp (-((u : ℝ) / SC)) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [← hpow]
  exact (iterSqLo_sound 8 (expNegSmallLo_nonneg t) hbase).2

lemma expNegHi_sound {u : ℤ} (hu0 : 0 ≤ u) (hu1 : u ≤ 256 * SC) :
    exp (-((u : ℝ) / SC)) ≤ ((expNegHi u : ℤ) : ℝ) / SC := by
  unfold expNegHi
  set t := fdiv u 256
  have ht0 : 0 ≤ t := Int.ediv_nonneg hu0 (by decide)
  have ht1 : t ≤ SC := by
    have := fdiv_le_div (a := u) (b := 256) (by decide)
    have huR : (u : ℝ) / 256 ≤ SC := by rw [div_le_iff₀ (by norm_num)]; exact_mod_cast hu1
    exact_mod_cast le_trans this huR
  have ht_le : (t : ℝ) / SC ≤ (u : ℝ) / (256 * SC) := by
    have h1 := fdiv_le_div (a := u) (b := 256) (by decide)
    push_cast at h1
    have h2 : (t : ℝ) * 256 ≤ u := (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mp h1
    rw [div_le_div_iff₀ SC_pos (mul_pos (by norm_num) SC_pos)]; nlinarith [SC_pos]
  have hbase : exp (-((u : ℝ) / (256 * SC))) ≤ (expNegSmallHi t : ℝ) / SC :=
    le_trans (exp_le_exp.mpr (by linarith)) (expNegSmallHi_sound ht0 ht1)
  have hpow : (exp (-((u : ℝ) / (256 * SC)))) ^ (2 ^ 8 : ℕ) = exp (-((u : ℝ) / SC)) := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [← hpow]
  exact iterSqHi_sound 8 (exp_pos _).le hbase

private lemma expNeg_hi_const {u c : ℤ} {r : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 256 * SC)
    (hc : expNegHi u ≤ c) (hr : (u : ℝ) / SC = r) : exp (-r) ≤ (c : ℝ) / SC := by
  have hs := expNegHi_sound hu0 hu1
  rw [hr] at hs
  exact le_trans hs (div_le_div_of_nonneg_right (Int.cast_le.mpr hc) SC_pos.le)

lemma exp_neg_eight_le : exp (-8 : ℝ) ≤ 1 / 2000 := by
  have h := expNeg_hi_const (u := 8000000000) (c := 500000) (r := 8) (by decide) (by decide) (by decide) (by simp [SC]; norm_num)
  simp only [SC] at h; linarith

lemma log_two_le : log 2 ≤ 694 / 1000 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h := expNeg_hi_const (u := 694000000) (c := 500000000) (r := 694 / 1000) (by decide) (by decide) (by decide) (by simp [SC]; norm_num)
  simp only [SC] at h; rw [exp_neg] at h
  have := inv_anti₀ (inv_pos.mpr (exp_pos _)) (le_trans h (by norm_num : (500000000 : ℝ) / 1000000000 ≤ 1 / 2))
  rw [inv_inv] at this; have : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
  linarith

lemma log_100_ge : (460 / 100 : ℝ) ≤ log 100 := by
  rw [le_log_iff_exp_le (by norm_num)]
  have hs := expNegLo_sound (u := 4600000000) (by decide) (by decide)
  have hc : (10000000 : ℝ) ≤ expNegLo 4600000000 := by exact_mod_cast (by decide : 10000000 ≤ expNegLo 4600000000)
  rw [show ((4600000000 : ℤ) : ℝ) / SC = 460 / 100 by simp [SC]; norm_num] at hs
  have hR : 1 / 100 ≤ exp (-(460 / 100 : ℝ)) := le_trans (by simp [SC]; linarith) hs
  rw [exp_neg] at hR
  have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 100) hR
  rw [inv_inv] at this; have : (1 / 100 : ℝ)⁻¹ = 100 := by norm_num
  linarith

lemma log_5000_le : log 5000 ≤ 852 / 100 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h := expNeg_hi_const (u := 8520000000) (c := 200000) (r := 852 / 100) (by decide) (by decide) (by decide) (by simp [SC]; norm_num)
  simp only [SC] at h; rw [exp_neg] at h
  have := inv_anti₀ (inv_pos.mpr (exp_pos _)) (le_trans h (by norm_num : (200000 : ℝ) / 1000000000 ≤ 1 / 5000))
  rw [inv_inv] at this; have : (1 / 5000 : ℝ)⁻¹ = 5000 := by norm_num
  linarith

noncomputable def Afn (u : ℝ) : ℝ := 1 + (49 / 100 : ℝ) * (1 - exp (-u)) ^ 2
noncomputable def wfn (u : ℝ) : ℝ := 2 * u - log (Afn u)
noncomputable def Gfn (u : ℝ) : ℝ := sqrt (Afn u * F (wfn u))

lemma Afn_ge_one (u : ℝ) : 1 ≤ Afn u := by unfold Afn; linarith [show 0 ≤ (49 / 100 : ℝ) * (1 - exp (-u)) ^ 2 by positivity]

lemma Afn_le (u : ℝ) (hu : 0 < u) : Afn u ≤ 149 / 100 := by
  unfold Afn
  have h1 := exp_pos (-u)
  have h2 : exp (-u) < 1 := by rw [exp_lt_one_iff]; linarith
  nlinarith

lemma wfn_pos {u : ℝ} (hu : 0 < u) : 0 < wfn u := by
  unfold wfn
  have h1 := exp_pos (-u)
  have h2 : exp (-u) < 1 := by rw [exp_lt_one_iff]; linarith
  have hs : 1 - exp (-u) ≤ u := by linarith [add_one_le_exp (-u)]
  have hA : Afn u ≤ 1 + u ^ 2 := by unfold Afn; nlinarith
  have hlog : log (Afn u) ≤ Afn u - 1 := log_le_sub_one_of_pos (by linarith [Afn_ge_one u])
  have hA2 := Afn_le u hu
  by_cases hu1 : u ≤ 1 <;> nlinarith

lemma Gfn_eq_g_div {u : ℝ} (hu : 0 < u) : Gfn u = gfn (1 - exp (-u)) / exp (-u) := by
  have hx := exp_pos (-u); have hw := wfn_pos hu; have hA : 0 < Afn u := by linarith [Afn_ge_one u]
  have hp_eq : pfn (1 - exp (-u)) (1 - exp (-u)) = exp (-wfn u) := by
    rw [pfn_eq]; simp only [sub_sub_cancel, wfn, neg_sub, exp_sub, exp_log hA]
    have h2 : exp (2 * u) = (exp (-u))⁻¹ ^ 2 := by rw [exp_neg, inv_inv, ← exp_nat_mul]; norm_num
    rw [h2]; unfold Afn; field_simp [hx.ne']
  have hAF : Afn u * F (wfn u) = h (pfn (1 - exp (-u)) (1 - exp (-u))) / exp (-u) ^ 2 := by
    rw [F_eq_h_div, ← hp_eq]; rw [hp_eq]; simp only [wfn, neg_sub, exp_sub, exp_log hA]
    have h2 : exp (2 * u) = (exp (-u))⁻¹ ^ 2 := by rw [exp_neg, inv_inv, ← exp_nat_mul]; norm_num
    rw [h2]; field_simp [hx.ne', hA.ne']
  unfold Gfn gfn
  rw [hAF, sqrt_div (h_nonneg (by rw [hp_eq]; positivity) (by rw [hp_eq, exp_le_one_iff]; linarith)), sqrt_sq hx.le]

def Ineq2UV (u v : ℝ) : Prop :=
  (40501 / 50000 : ℝ) * (F u + F v) ≤ (17 / 20 : ℝ) * F (u + v) + (3 / 20 : ℝ) * Gfn u * Gfn v

lemma ineq2_tail {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hsum : 20 ≤ u + v) : Ineq2UV u v := by
  unfold Ineq2UV
  have h1 := F_ge_add_one_sub_exp (add_pos hu hv)
  have h2 : exp (-(u + v)) ≤ exp (-8) := exp_le_exp.mpr (by linarith)
  have hFuv : u + v + 1 - 1 / 2000 ≤ F (u + v) := by linarith [h1, h2, exp_neg_eight_le]
  have hFu := F_le_add_one hu; have hFv := F_le_add_one hv
  have hG : 0 ≤ Gfn u * Gfn v := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  nlinarith

private lemma neg_log_one_sub_exp_le {w : ℝ} (hw : 0 < w) :
    -log (1 - exp (-w)) ≤ log (1 / w) + w ∧ 0 ≤ -log (1 - exp (-w)) := by
  have h1 : w ≤ exp w - 1 := by linarith [add_one_le_exp w]
  have hprod : exp w * exp (-w) = 1 := by rw [← exp_add]; simp
  have h1mew : w * exp (-w) ≤ 1 - exp (-w) := by nlinarith [mul_le_mul_of_nonneg_right h1 (exp_pos (-w)).le]
  have hl := log_le_log (mul_pos hw (exp_pos (-w))) h1mew
  rw [log_mul hw.ne' (exp_pos (-w)).ne', log_exp] at hl
  rw [one_div, log_inv]
  have hlt : exp (-w) < 1 := by rw [exp_lt_one_iff]; linarith
  have hln := log_nonpos (x := 1 - exp (-w)) (by linarith) (by linarith [exp_pos (-w)])
  exact ⟨by linarith, by linarith⟩

lemma F_double_ge_corner {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 100) :
    (173 / 100 : ℝ) * F w ≤ F (2 * w) := by
  have he2w : 2 * w ≤ exp (2 * w) - 1 := by linarith [add_one_le_exp (2 * w)]
  have h1me2w : 1 - exp (-(2 * w)) ≤ 2 * w := by linarith [add_one_le_exp (-(2 * w))]
  have h1me2w_pos : 0 < 1 - exp (-(2 * w)) := by
    have : exp (-(2 * w)) < 1 := by rw [exp_lt_one_iff]; linarith
    linarith
  have hlog2w : log (1 / w) - log 2 ≤ -log (1 - exp (-(2 * w))) := by
    have h1 := log_le_log h1me2w_pos h1me2w
    rw [show log (2 * w) = log 2 - log (1 / w) by rw [log_mul (by norm_num) hw0.ne', one_div, log_inv]; ring] at h1; linarith
  have hL_ge : (460 / 100 : ℝ) ≤ log (1 / w) :=
    le_trans log_100_ge (log_le_log (by norm_num) (by rw [le_div_iff₀ hw0]; linarith))
  have hF2w_lo : 2 * w * (log (1 / w) + 1 - 694 / 1000) ≤ F (2 * w) := by
    unfold F; nlinarith [mul_le_mul he2w hlog2w (show 0 ≤ log (1 / w) - log 2 by linarith [hL_ge, log_two_le]) (by linarith : 0 ≤ exp (2 * w) - 1), log_two_le]
  have hew_hi : exp w - 1 ≤ (1011 / 1000 : ℝ) * w := by
    have h1 : 1 - w ≤ exp (-w) := by linarith [add_one_le_exp (-w)]
    rw [exp_neg] at h1; have h2 := inv_anti₀ (by linarith : 0 < 1 - w) h1; rw [inv_inv] at h2
    have h3 : (1 - w)⁻¹ - 1 ≤ (1011 / 1000 : ℝ) * w := by
      have : 0 < 1 - w := by linarith
      rw [← one_div, div_sub_one this.ne', div_le_iff₀ this]; nlinarith
    linarith
  have ⟨hlogw_hi, hl0⟩ := neg_log_one_sub_exp_le hw0
  have hFw_hi : F w ≤ w * ((1011 / 1000 : ℝ) * log (1 / w) + 1011 / 1000) := by
    unfold F; nlinarith [mul_le_mul hew_hi hlogw_hi hl0 (by positivity)]
  nlinarith

lemma G_sq_ge_corner {w : ℝ} (hw0 : 0 < w) (hw1 : w ≤ 1 / 100) :
    (172 / 100 : ℝ) * F w ≤ Gfn w ^ 2 := by
  have hA1 := Afn_ge_one w; have hw_pos := wfn_pos hw0
  rw [Gfn, sq_sqrt (mul_nonneg (by linarith) (F_pos hw_pos).le)]
  have hs : 1 - exp (-w) ≤ w := by linarith [add_one_le_exp (-w)]
  have hs0 : 0 ≤ 1 - exp (-w) := by
    have : exp (-w) ≤ 1 := by rw [exp_le_one_iff]; linarith
    linarith
  have hlogA : log (Afn w) ≤ (5 / 1000 : ℝ) * w := by
    have h1 := log_le_sub_one_of_pos (show 0 < Afn w by linarith)
    unfold Afn at h1 ⊢; nlinarith
  have hw_lo : (1995 / 1000 : ℝ) * w ≤ wfn w := by unfold wfn; linarith
  have hsec := F_secant_le (show 0 < w / 1000 by linarith) (show w / 1000 < 2 * w by linarith)
    (show (0 : ℝ) ≤ 1994 / 1999 by norm_num) (show (1994 / 1999 : ℝ) ≤ 1 by norm_num)
  have harg : (1 - (1994 / 1999 : ℝ)) * (w / 1000) + (1994 / 1999 : ℝ) * (2 * w) = (1995 / 1000 : ℝ) * w := by ring
  rw [harg] at hsec
  have hF_mono := F_strictMono.monotoneOn (show 0 < (1995 / 1000 : ℝ) * w by linarith) hw_pos hw_lo
  have hpos : 0 ≤ (1 - (1994 / 1999 : ℝ)) * F (w / 1000) := mul_nonneg (by norm_num) (F_pos (by linarith)).le
  have hF2 := F_double_ge_corner hw0 hw1
  have hF_ge : (172 / 100 : ℝ) * F w ≤ F (wfn w) := by linarith [F_pos hw0]
  nlinarith [(F_pos hw0)]

lemma ineq2_corner {u v : ℝ} (hv0 : 0 < v) (hvu : v ≤ u) (hu1 : u ≤ 1 / 100) : Ineq2UV u v := by
  unfold Ineq2UV
  have hu0 : 0 < u := lt_of_lt_of_le hv0 hvu
  set a := sqrt (F v); set b := sqrt (F u)
  have ha0 : 0 < a := sqrt_pos.mpr (F_pos hv0); have hb0 : 0 < b := sqrt_pos.mpr (F_pos hu0)
  have ha2 : a ^ 2 = F v := sq_sqrt (F_pos hv0).le; have hb2 : b ^ 2 = F u := sq_sqrt (F_pos hu0).le
  have hab : a ≤ b := sqrt_le_sqrt (F_strictMono.monotoneOn hv0 hu0 hvu)
  have hF1 : b ^ 2 ≤ F (u + v) := by rw [hb2]; exact F_strictMono.monotoneOn hu0 (add_pos hu0 hv0) (by linarith)
  have hF2 : (173 / 200 : ℝ) * (a ^ 2 + b ^ 2) ≤ F (u + v) := by
    set m := (u + v) / 2
    have hm0 : 0 < m := by simp only [m]; linarith
    have hm1 : m ≤ 1 / 100 := by simp only [m]; linarith
    have hd := F_double_ge_corner hm0 hm1
    rw [show 2 * m = u + v by simp only [m]; ring] at hd
    have hconc : (1 / 2 : ℝ) * F v + (1 / 2 : ℝ) * F u ≤ F m := by
      rcases hvu.eq_or_lt with rfl | hlt
      · rw [show m = v by simp only [m]; ring]; linarith
      · have := F_secant_le hv0 hlt (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        rw [show (1 - (1 / 2 : ℝ)) * v + (1 / 2 : ℝ) * u = m by simp only [m]; ring] at this; linarith
    rw [ha2, hb2]; linarith
  have hG : (172 / 100 : ℝ) * (a * b) ≤ Gfn u * Gfn v := by
    have hGu : sqrt (172 / 100 : ℝ) * b ≤ Gfn u := by
      have : (sqrt (172 / 100 : ℝ) * b) ^ 2 ≤ Gfn u ^ 2 := by rw [mul_pow, sq_sqrt (by norm_num), hb2]; exact G_sq_ge_corner hu0 hu1
      nlinarith [show 0 ≤ sqrt (172 / 100 : ℝ) * b by positivity, show 0 ≤ Gfn u from sqrt_nonneg _]
    have hGv : sqrt (172 / 100 : ℝ) * a ≤ Gfn v := by
      have : (sqrt (172 / 100 : ℝ) * a) ^ 2 ≤ Gfn v ^ 2 := by rw [mul_pow, sq_sqrt (by norm_num), ha2]; exact G_sq_ge_corner hv0 (le_trans hvu hu1)
      nlinarith [show 0 ≤ sqrt (172 / 100 : ℝ) * a by positivity, show 0 ≤ Gfn v from sqrt_nonneg _]
    have hmul := mul_le_mul hGu hGv (by positivity) (sqrt_nonneg _)
    have : sqrt (172 / 100 : ℝ) * b * (sqrt (172 / 100 : ℝ) * a) = (172 / 100 : ℝ) * (a * b) := by
      calc _ = (sqrt (172 / 100 : ℝ) * sqrt (172 / 100 : ℝ)) * (a * b) := by ring
        _ = (172 / 100 : ℝ) * (a * b) := by rw [mul_self_sqrt (by norm_num)]
    linarith
  rw [← ha2, ← hb2]
  by_cases hcase : a ≤ (39 / 100 : ℝ) * b
  · have h1 := mul_le_mul_of_nonneg_right hcase ha0.le
    have h2 := mul_le_mul_of_nonneg_right hcase hb0.le
    nlinarith
  · have hgt : (39 / 100 : ℝ) * b < a := not_le.mp hcase
    have hprod : 0 ≤ (a - (39 / 100 : ℝ) * b) * (b - a) := mul_nonneg (by linarith) (by linarith)
    nlinarith

lemma ineq2_strip {u v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 5000) (hu1 : 1 / 100 ≤ u) : Ineq2UV u v := by
  unfold Ineq2UV
  have hu0 : 0 < u := by linarith
  have hFuv : F u ≤ F (u + v) := F_strictMono.monotoneOn hu0 (add_pos hu0 hv0) (by linarith)
  have hG : 0 ≤ Gfn u * Gfn v := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hFv_hi : F v ≤ 2 / 1000 := by
    have hm := F_strictMono.monotoneOn hv0 (by norm_num) hv1
    have hF5 : F (1 / 5000 : ℝ) ≤ 2 / 1000 := by
      unfold F; set w : ℝ := 1 / 5000
      have hew : exp w - 1 ≤ (1001 / 1000 : ℝ) * w := by
        have h1 : 1 - w ≤ exp (-w) := by linarith [add_one_le_exp (-w)]
        rw [exp_neg] at h1; have h2 := inv_anti₀ (by norm_num : 0 < 1 - w) h1
        rw [inv_inv] at h2; norm_num [w] at h2 ⊢; linarith
      have ⟨hlog0, hl0⟩ := neg_log_one_sub_exp_le (by norm_num : 0 < w)
      have hlw : log (1 / w) = log 5000 := by simp [w]
      rw [hlw] at hlog0
      have hlog : -log (1 - exp (-w)) ≤ 852 / 100 + w := le_trans hlog0 (add_le_add log_5000_le le_rfl)
      have he0 : 0 ≤ exp w - 1 := by linarith [add_one_le_exp w]
      have hmul := mul_le_mul hew hlog hl0 (by norm_num [w] : 0 ≤ (1001 / 1000 : ℝ) * w)
      norm_num [w] at hmul ⊢; linarith
    linarith
  have hFu_lo : (56 / 1000 : ℝ) ≤ F u := by
    have hm := F_strictMono.monotoneOn (by norm_num) hu0 hu1
    have hF100 : (56 / 1000 : ℝ) ≤ F (1 / 100 : ℝ) := by
      unfold F; set w : ℝ := 1 / 100
      have hew : w ≤ exp w - 1 := by linarith [add_one_le_exp w]
      have h1mew : 1 - exp (-w) ≤ w := by linarith [add_one_le_exp (-w)]
      have hpos : 0 < 1 - exp (-w) := by
        have : exp (-w) < 1 := by rw [exp_lt_one_iff]; norm_num [w]
        linarith
      have hlog : (460 / 100 : ℝ) ≤ -log (1 - exp (-w)) := by
        have h1 := log_le_log hpos h1mew; have hlw : log w = -log 100 := by simp [w]
        rw [hlw] at h1; linarith [log_100_ge]
      have hmul := mul_le_mul hew hlog (by norm_num) (by linarith)
      norm_num [w] at hmul ⊢; linarith
    linarith
  nlinarith

-- ============================================================================
-- SECTION 4: Witness-Free Adaptive Verifier & Soundness (ZERO native_decide!)
-- ============================================================================

def approxNegLogUnit (z k : ℤ) : ℤ :=
  let y := fdiv ((SC - z) * SC) (SC + z)
  let y2 := fdiv (y * y) SC; let y3 := fdiv (y2 * y) SC
  let y5 := fdiv (y3 * y2) SC; let y7 := fdiv (y5 * y2) SC; let y9 := fdiv (y7 * y2) SC
  k * 693147181 + 2 * (y + fdiv y3 3 + fdiv y5 5 + fdiv y7 7 + fdiv y9 9)

def approxNegLogAux : Nat → Int → Int → Int
  | 0, z, k => approxNegLogUnit z k
  | n + 1, z, k => if z * 2 ≤ SC then approxNegLogAux n (z * 2) (k + 1) else approxNegLogUnit z k

def approxNegLog (z : ℤ) : ℤ := approxNegLogAux 30 z 0

def approxSqrtAux : Nat → Int → Int → Int
  | 0, _, g => g
  | n + 1, x, g => if g ≤ 0 then 0 else approxSqrtAux n x (fdiv (g + fdiv x g) 2)

def approxSqrt (x : ℤ) : ℤ :=
  if x ≤ 0 then 0 else
    let g := approxSqrtAux 18 x (if x > SC * SC then fdiv x SC else SC)
    if g * g > x then g - 1 else g

def checkNegLog (zLo zHi lLo lHi : ℤ) : Bool :=
  decide (0 ≤ lLo) && decide (lLo ≤ lHi) && decide (lHi ≤ 256 * SC) &&
  decide (0 < zLo) && decide (zHi ≤ SC) &&
  decide (zHi ≤ expNegLo lLo) && decide (expNegHi lHi ≤ zLo)

lemma checkNegLog_sound {zLo zHi lLo lHi : ℤ} {z : ℝ}
    (hc : checkNegLog zLo zHi lLo lHi = true)
    (hzLo : (zLo : ℝ) / SC ≤ z) (hzHi : z ≤ (zHi : ℝ) / SC) :
    (lLo : ℝ) / SC ≤ -log z ∧ -log z ≤ (lHi : ℝ) / SC := by
  simp only [checkNegLog, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hl0, hll⟩, hlMax⟩, hz0⟩, _⟩, h1⟩, h2⟩
  have hzpos : 0 < z := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hz0) SC_pos) hzLo
  have hlHi0 : 0 ≤ lHi := le_trans hl0 hll
  have hlLoMax : lLo ≤ 256 * SC := le_trans hll hlMax
  constructor
  · have hstep := le_trans hzHi (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h1) SC_pos.le)
      (expNegLo_sound hl0 hlLoMax))
    have hlog := log_le_log hzpos hstep; rw [log_exp] at hlog; linarith
  · have hstep := le_trans (expNegHi_sound hlHi0 hlMax)
      (le_trans (div_le_div_of_nonneg_right (Int.cast_le.mpr h2) SC_pos.le) hzLo)
    have hlog := log_le_log (exp_pos _) hstep; rw [log_exp] at hlog; linarith

def evalF (u : ℤ) : Option (Int × Int × Int × Int) :=
  if u ≥ 8 * SC then
    some (u + SC - 500000, u + SC, SC, SC + 1000000)
  else
    let xLo := expNegLo u; let xHi := expNegHi u
    if decide (0 < xLo) && decide (xHi < SC) then
      let zLo := SC - xHi; let zHi := SC - xLo
      let l0 := approxNegLog zHi - 5000
      let lLo := max 0 l0
      let lHi := approxNegLog zLo + 5000
      if checkNegLog zLo zHi lLo lHi then
        some (u + fdiv (zLo * lLo) xHi, u + cdiv (zHi * lHi) xLo, fdiv (lLo * SC) xHi, cdiv (lHi * SC) xLo)
      else none
    else none

lemma evalF_sound {u fLo fHi fpLo fpHi : ℤ} (hu : 0 < u)
    (he : evalF u = some (fLo, fHi, fpLo, fpHi)) :
    (fLo : ℝ) / SC ≤ F ((u : ℝ) / SC) ∧ F ((u : ℝ) / SC) ≤ (fHi : ℝ) / SC ∧
    (fpLo : ℝ) / SC ≤ Fp ((u : ℝ) / SC) ∧ Fp ((u : ℝ) / SC) ≤ (fpHi : ℝ) / SC := by
  set r : ℝ := (u : ℝ) / SC
  have hr : 0 < r := div_pos (Int.cast_pos.mpr hu) SC_pos
  unfold evalF at he
  by_cases h8 : u ≥ 8 * SC
  · rw [if_pos h8] at he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    have hr8 : (8 : ℝ) ≤ r := by
      have : (8 : ℝ) * SC ≤ u := by exact_mod_cast h8
      rw [le_div_iff₀ SC_pos]; linarith
    have hexp : exp (-r) ≤ 1 / 2000 := le_trans (exp_le_exp.mpr (by linarith)) exp_neg_eight_le
    have hz1 : exp (-r) < 1 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := F_ge_add_one_sub_exp hr
      rw [show ((u + SC - 500000 : ℤ) : ℝ) / SC = r + 1 - 1 / 2000 by simp [r, SC]; ring]; linarith
    · rw [show ((u + SC : ℤ) : ℝ) / SC = r + 1 by simp [r, SC]; ring]; exact F_le_add_one hr
    · have := neg_log_one_sub_ge hz1
      rw [div_self SC_pos.ne']; unfold Fp
      nlinarith [mul_le_mul_of_nonneg_left this (exp_pos r).le,
        show exp r * exp (-r) = 1 by rw [← exp_add]; simp]
    · have h1 := neg_log_one_sub_le hz1
      rw [show ((SC + 1000000 : ℤ) : ℝ) / SC = 1 + 1 / 1000 by simp [SC]; ring]; unfold Fp
      have h2 : exp r * (exp (-r) / (1 - exp (-r))) = 1 / (1 - exp (-r)) := by
        rw [show exp r * (exp (-r) / (1 - exp (-r))) = (exp r * exp (-r)) / (1 - exp (-r)) by ring,
          show exp r * exp (-r) = 1 by rw [← exp_add]; simp]
      have h3 : 1 / (1 - exp (-r)) ≤ 1 + 1 / 1000 := by rw [div_le_iff₀ (by linarith)]; linarith
      nlinarith [mul_le_mul_of_nonneg_left h1 (exp_pos r).le]
  · rw [if_neg h8] at he; dsimp only at he
    split_ifs at he with hc hnl
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨hxLo0, hxHi1⟩
    have huMax : u ≤ 256 * SC := by omega
    have hxLo_le := expNegLo_sound hu.le huMax
    have hxHi_ge := expNegHi_sound hu.le huMax
    have hxLo_pos : (0 : ℝ) < (expNegLo u : ℝ) / SC := div_pos (Int.cast_pos.mpr hxLo0) SC_pos
    have hxHi_pos_int : (0 : ℤ) < expNegHi u := by
      have hleR : (expNegLo u : ℝ) ≤ expNegHi u := (div_le_div_iff_of_pos_right SC_pos).mp (le_trans hxLo_le hxHi_ge)
      have hle : expNegLo u ≤ expNegHi u := Int.cast_le.mp hleR
      omega
    have hxHi_pos : (0 : ℝ) < (expNegHi u : ℝ) / SC := div_pos (Int.cast_pos.mpr hxHi_pos_int) SC_pos
    set zLo := SC - expNegHi u; set zHi := SC - expNegLo u
    set lLo := max 0 (approxNegLog zHi - 5000)
    set lHi := approxNegLog zLo + 5000
    have hzLo : (zLo : ℝ) / SC ≤ 1 - exp (-r) := by simp only [zLo]; push_cast; rw [sub_div, div_self SC_pos.ne']; linarith
    have hzHi : 1 - exp (-r) ≤ (zHi : ℝ) / SC := by simp only [zHi]; push_cast; rw [sub_div, div_self SC_pos.ne']; linarith
    have hL := checkNegLog_sound hnl hzLo hzHi
    simp only [checkNegLog, Bool.and_eq_true, decide_eq_true_eq] at hnl
    have hlLo0 : 0 ≤ lLo := hnl.1.1.1.1.1.1
    have hlHi0 : 0 ≤ lHi := le_trans hlLo0 hnl.1.1.1.1.1.2
    have hprod : exp r * exp (-r) = 1 := by rw [← exp_add]; simp
    have hFeq : F r = r + (1 - exp (-r)) / exp (-r) * (-log (1 - exp (-r))) := by
      unfold F; field_simp [(exp_pos (-r)).ne']
      have hdiff : exp (-r) * (exp r - 1) = 1 - exp (-r) := by linarith
      have : exp (-r) * (r - (exp r - 1) * log (1 - exp (-r))) =
          r * exp (-r) - exp (-r) * (exp r - 1) * log (1 - exp (-r)) := by ring
      rw [this, hdiff]; ring
    have hFpeq : Fp r = (-log (1 - exp (-r))) / exp (-r) := by
      unfold Fp; field_simp [(exp_pos (-r)).ne']; rw [hprod]; ring
    have hSC := SC_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hFeq]; push_cast; rw [add_div]
      have h1 := fdiv_mul_div_le (a := zLo) (b := lLo) hxHi_pos_int
      have h2 : (zLo : ℝ) / expNegHi u ≤ (1 - exp (-r)) / exp (-r) := by
        rw [show (zLo : ℝ) / expNegHi u = ((zLo : ℝ) / SC) / ((expNegHi u : ℝ) / SC) by field_simp [hSC.ne'],
          div_le_div_iff₀ hxHi_pos (exp_pos (-r))]
        exact mul_le_mul hzLo hxHi_ge (exp_pos (-r)).le (by have := exp_lt_one_iff.mpr (by linarith : -r < 0); linarith)
      have h1me_nn : 0 ≤ 1 - exp (-r) := by have : (expNegHi u : ℝ) / SC < 1 := (div_lt_one hSC).mpr (by exact_mod_cast hxHi1); linarith
      linarith [mul_le_mul h2 hL.1 (div_nonneg (by exact_mod_cast hlLo0) hSC.le) (div_nonneg h1me_nn (exp_pos (-r)).le)]
    · rw [hFeq]; push_cast; rw [add_div]
      have h1 := div_mul_le_cdiv (a := zHi) (b := lHi) hxLo0
      have h2 : (1 - exp (-r)) / exp (-r) ≤ (zHi : ℝ) / expNegLo u := by
        rw [show (zHi : ℝ) / expNegLo u = ((zHi : ℝ) / SC) / ((expNegLo u : ℝ) / SC) by field_simp [hSC.ne'],
          div_le_div_iff₀ (exp_pos (-r)) hxLo_pos]
        exact mul_le_mul hzHi hxLo_le hxLo_pos.le (by have := exp_lt_one_iff.mpr (by linarith : -r < 0); linarith)
      have hzHi_nn : 0 ≤ zHi := by
        have hxLo_le_SC : expNegLo u ≤ SC := Int.cast_le.mp ((div_le_one hSC).mp (le_trans hxLo_le (by rw [exp_le_one_iff]; linarith)))
        simp only [zHi]; omega
      linarith [mul_le_mul h2 hL.2 (le_trans (div_nonneg (by exact_mod_cast hlLo0) hSC.le) hL.1) (div_nonneg (by exact_mod_cast hzHi_nn) (Int.cast_pos.mpr hxLo0).le)]
    · rw [hFpeq]
      have h1 := fdiv_mul_div_le (a := lLo) (b := SC) hxHi_pos_int
      rw [div_self hSC.ne', mul_one, show (lLo : ℝ) / expNegHi u = ((lLo : ℝ) / SC) / ((expNegHi u : ℝ) / SC) by field_simp [hSC.ne']] at h1
      refine le_trans h1 ?_; rw [div_le_div_iff₀ hxHi_pos (exp_pos (-r))]
      exact mul_le_mul hL.1 hxHi_ge (exp_pos (-r)).le (le_trans (div_nonneg (by exact_mod_cast hlLo0) hSC.le) hL.1)
    · rw [hFpeq]
      have h1 := div_mul_le_cdiv (a := lHi) (b := SC) hxLo0
      rw [div_self hSC.ne', mul_one, show (lHi : ℝ) / expNegLo u = ((lHi : ℝ) / SC) / ((expNegLo u : ℝ) / SC) by field_simp [hSC.ne']] at h1
      refine le_trans ?_ h1; rw [div_le_div_iff₀ (exp_pos (-r)) hxLo_pos]
      exact mul_le_mul hL.2 hxLo_le hxLo_pos.le (div_nonneg (by exact_mod_cast hlHi0) hSC.le)

lemma sqrt_concave {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * sqrt x + t * sqrt y ≤ sqrt ((1 - t) * x + t * y) := by
  have h1mt : 0 ≤ 1 - t := by linarith
  rw [le_sqrt (by positivity) (by positivity)]
  have hxsq : sqrt x * sqrt x = x := mul_self_sqrt hx
  have hysq : sqrt y * sqrt y = y := mul_self_sqrt hy
  have hdiff : ((1 - t) * x + t * y) - ((1 - t) * sqrt x + t * sqrt y) ^ 2 =
      (1 - t) * t * (sqrt x - sqrt y) ^ 2 := by
    calc ((1 - t) * x + t * y) - ((1 - t) * sqrt x + t * sqrt y) ^ 2
        = (1 - t) * (sqrt x * sqrt x) + t * (sqrt y * sqrt y) -
          ((1 - t) * sqrt x + t * sqrt y) ^ 2 := by rw [hxsq, hysq]
      _ = (1 - t) * t * (sqrt x - sqrt y) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg h1mt ht0) (sq_nonneg (sqrt x - sqrt y))]

def evalG (u1 u2 : ℤ) : Option (Int × Int) :=
  if u1 ≥ 8 * SC then
    let g1 := approxSqrt (1480000000 * (2 * u1))
    let g2 := approxSqrt (1480000000 * (2 * u2))
    if decide (0 ≤ g1) && decide (0 ≤ g2) &&
       decide (g1 * g1 ≤ 1480000000 * (2 * u1)) &&
       decide (g2 * g2 ≤ 1480000000 * (2 * u2)) then some (g1, g2)
    else none
  else
    let x1Hi := expNegHi u1
    let x2Lo := if u2 ≥ 8 * SC then 0 else expNegLo u2
    let s1Lo := SC - x1Hi; let s2Hi := SC - x2Lo
    let aLo := SC + fdiv (49 * s1Lo * s1Lo) (100 * SC)
    let aHi := SC + cdiv (49 * s2Hi * s2Hi) (100 * SC)
    let invA := fdiv (SC * SC) aHi
    if decide (invA ≤ 0) then none else
    let lA := approxNegLog invA + 5000
    if decide (lA < 0) || decide (lA > 256 * SC) || decide (expNegHi lA * aHi > SC * SC) then none else
    let w1 := 2 * u1 - lA; let w2 := 2 * u2 - lA
    if decide (w1 ≤ 0) then none else
    match evalF w1, evalF w2 with
    | some (f1Lo, _, _, _), some (f2Lo, _, _, _) =>
      if decide (f1Lo < 0) || decide (f2Lo < 0) then none else
      let g1 := approxSqrt (aLo * f1Lo); let g2 := approxSqrt (aLo * f2Lo)
      if decide (0 ≤ g1) && decide (0 ≤ g2) &&
         decide (g1 * g1 ≤ aLo * f1Lo) && decide (g2 * g2 ≤ aLo * f2Lo) then some (g1, g2)
      else none
    | _, _ => none

lemma evalG_sound {u1 u2 g1 g2 : ℤ} (hu1 : 0 < u1) (h12 : u1 < u2)
    (he : evalG u1 u2 = some (g1, g2)) :
    0 ≤ g1 ∧ 0 ≤ g2 ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (1 - t) * ((g1 : ℝ) / SC) + t * ((g2 : ℝ) / SC) ≤
        Gfn ((1 - t) * ((u1 : ℝ) / SC) + t * ((u2 : ℝ) / SC)) := by
  have hSC := SC_pos
  set r1 : ℝ := (u1 : ℝ) / SC; set r2 : ℝ := (u2 : ℝ) / SC
  have hr1 : 0 < r1 := div_pos (Int.cast_pos.mpr hu1) hSC
  have hr12 : r1 < r2 := div_lt_div_of_pos_right (Int.cast_lt.mpr h12) hSC
  have hr2 : 0 < r2 := lt_trans hr1 hr12
  unfold evalG at he
  by_cases h8 : u1 ≥ 8 * SC
  · rw [if_pos h8] at he; dsimp only at he
    split at he
    · rename_i hok
      simp only [Option.some.injEq, Prod.mk.injEq] at he
      rcases he with ⟨hg1_eq, hg2_eq⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨⟨hg1, hg2⟩, hsq1⟩, hsq2⟩
      rw [hg1_eq] at hg1 hsq1; rw [hg2_eq] at hg2 hsq2
      refine ⟨hg1, hg2, fun t ht0 ht1 => ?_⟩
      set u : ℝ := (1 - t) * r1 + t * r2
      have hu8 : (8 : ℝ) ≤ u := by
        have : (8 : ℝ) ≤ r1 := by
          have : (8 : ℝ) * SC ≤ u1 := by exact_mod_cast h8
          rw [le_div_iff₀ hSC]; linarith
        nlinarith
      have hA_lo : (148 / 100 : ℝ) ≤ Afn u := by
        unfold Afn
        have hexp : exp (-u) ≤ 1 / 2000 := le_trans (exp_le_exp.mpr (by linarith)) exp_neg_eight_le
        nlinarith
      have hF_lo : 2 * u ≤ F (wfn u) := by
        have hA_hi := Afn_le u (by linarith)
        have hlog : log (Afn u) ≤ 49 / 100 := by
          linarith [log_le_sub_one_of_pos (show 0 < Afn u by linarith [Afn_ge_one u])]
        have hw8 : (8 : ℝ) ≤ wfn u := by unfold wfn; linarith
        have hexp : exp (-wfn u) ≤ 1 / 2000 := le_trans (exp_le_exp.mpr (by linarith)) exp_neg_eight_le
        have h1 := F_ge_add_one_sub_exp (show 0 < wfn u by linarith)
        unfold wfn at h1 hexp ⊢; linarith
      have hg1_le : (g1 : ℝ) / SC ≤ sqrt ((148 / 100 : ℝ) * (2 * r1)) := by
        rw [show (148 / 100 : ℝ) * (2 * r1) = ((1480000000 : ℤ) : ℝ) / SC * (((2 * u1 : ℤ) : ℝ) / SC) by
          simp only [r1, SC]; push_cast; ring]
        exact le_sqrt_of_sq_int hg1 hsq1 (by simp [SC]; norm_num) (div_nonneg (by exact_mod_cast (by omega : 0 ≤ 2 * u1)) hSC.le)
      have hg2_le : (g2 : ℝ) / SC ≤ sqrt ((148 / 100 : ℝ) * (2 * r2)) := by
        rw [show (148 / 100 : ℝ) * (2 * r2) = ((1480000000 : ℤ) : ℝ) / SC * (((2 * u2 : ℤ) : ℝ) / SC) by
          simp only [r2, SC]; push_cast; ring]
        exact le_sqrt_of_sq_int hg2 hsq2 (by simp [SC]; norm_num) (div_nonneg (by exact_mod_cast (by omega : 0 ≤ 2 * u2)) hSC.le)
      have hcs := sqrt_concave (show (0 : ℝ) ≤ (148 / 100 : ℝ) * (2 * r1) by positivity)
        (show (0 : ℝ) ≤ (148 / 100 : ℝ) * (2 * r2) by positivity) ht0 ht1
      have hcomb : (1 - t) * ((148 / 100 : ℝ) * (2 * r1)) + t * ((148 / 100 : ℝ) * (2 * r2)) ≤ Afn u * F (wfn u) := by
        have : (1 - t) * ((148 / 100 : ℝ) * (2 * r1)) + t * ((148 / 100 : ℝ) * (2 * r2)) = (148 / 100 : ℝ) * (2 * u) := by
          simp only [u]; ring
        rw [this]; exact mul_le_mul hA_lo hF_lo (by linarith) (by linarith)
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hg1_le (by linarith)) (mul_le_mul_of_nonneg_left hg2_le ht0))
        (le_trans hcs (sqrt_le_sqrt hcomb))
    · cases he
  · rw [if_neg h8] at he; dsimp only at he
    set x1Hi := expNegHi u1
    set x2Lo := if u2 ≥ 8 * SC then 0 else expNegLo u2
    set s1Lo := SC - x1Hi; set s2Hi := SC - x2Lo
    set aLo := SC + fdiv (49 * s1Lo * s1Lo) (100 * SC)
    set aHi := SC + cdiv (49 * s2Hi * s2Hi) (100 * SC)
    set invA := fdiv (SC * SC) aHi
    split at he; · cases he
    rename_i hinvA
    simp only [decide_eq_true_eq, not_le] at hinvA
    set lA := approxNegLog invA + 5000
    split at he; · cases he
    rename_i hlA
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hlA
    rcases hlA with ⟨⟨hlA0, hlAMax⟩, hlAprod⟩
    set w1 := 2 * u1 - lA; set w2 := 2 * u2 - lA
    split at he; · cases he
    rename_i hw1
    simp only [decide_eq_true_eq, not_le] at hw1
    cases hFw1 : evalF w1 with
    | none => simp [hFw1] at he
    | some b1 =>
      rcases b1 with ⟨f1Lo, f1Hi, f1pLo, f1pHi⟩
      cases hFw2 : evalF w2 with
      | none => simp [hFw1, hFw2] at he
      | some b2 =>
        rcases b2 with ⟨f2Lo, f2Hi, f2pLo, f2pHi⟩
        simp only [hFw1, hFw2] at he
        split at he; · cases he
        rename_i hfnn
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hfnn
        split at he
        · rename_i hok
          simp only [Option.some.injEq, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at he hok
          rcases he with ⟨hg1_eq, hg2_eq⟩
          rcases hok with ⟨⟨⟨hg1, hg2⟩, hsq1⟩, hsq2⟩
          rw [hg1_eq] at hg1 hsq1; rw [hg2_eq] at hg2 hsq2
          refine ⟨hg1, hg2, fun t ht0 ht1 => ?_⟩
          set u : ℝ := (1 - t) * r1 + t * r2
          have hu_pos : 0 < u := by nlinarith
          have hu_ge : r1 ≤ u := by simp only [u]; nlinarith
          have hu_le : u ≤ r2 := by simp only [u]; nlinarith
          have hu1Max : u1 ≤ 256 * SC := by omega
          have hx1_ge : exp (-u) ≤ (x1Hi : ℝ) / SC := le_trans (exp_le_exp.mpr (by linarith)) (expNegHi_sound hu1.le hu1Max)
          have hx1_le : x1Hi ≤ SC := expNegHi_le_SC' hu1.le hu1Max
          have hs1_nn : (0 : ℝ) ≤ (s1Lo : ℝ) / SC := by simp only [s1Lo]; exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ SC - x1Hi)) hSC.le
          have hs1_le : (s1Lo : ℝ) / SC ≤ 1 - exp (-u) := by simp only [s1Lo]; push_cast; rw [sub_div, div_self hSC.ne']; linarith
          have hA_lo : (aLo : ℝ) / SC ≤ Afn u := by
            have h2 := fdiv_mul_div_le (a := 49 * s1Lo) (b := s1Lo) (c := 100 * SC) (by decide)
            push_cast at h2; simp only [aLo, Afn]; push_cast; rw [add_div, div_self hSC.ne']
            have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs1_nn hs1_le 2) (by norm_num : (0 : ℝ) ≤ 49 / 100)
            linarith [show ((49 : ℝ) * s1Lo / (100 * SC)) * (s1Lo / SC) = (49 / 100 : ℝ) * ((s1Lo : ℝ) / SC) ^ 2 by ring]
          have haLo_nn : (0 : ℝ) ≤ (aLo : ℝ) / SC := by
            have : (0 : ℤ) ≤ fdiv (49 * s1Lo * s1Lo) (100 * SC) :=
              Int.ediv_nonneg (mul_nonneg (mul_nonneg (by decide) (by omega)) (by omega)) (by decide)
            exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ aLo)) hSC.le
          have hx2_le : (x2Lo : ℝ) / SC ≤ exp (-u) := by
            refine le_trans ?_ (exp_le_exp.mpr (show -r2 ≤ -u by linarith))
            by_cases hu2_8 : u2 ≥ 8 * SC
            · simp only [x2Lo, hu2_8, ↓reduceIte]; simp; exact (exp_pos _).le
            · simp only [x2Lo, hu2_8, ↓reduceIte]; exact expNegLo_sound (by omega) (by omega)
          have h1me_nn : 0 ≤ 1 - exp (-u) := by
            have : exp (-u) < 1 := by rw [exp_lt_one_iff]; linarith
            linarith
          have hs2_ge : 1 - exp (-u) ≤ (s2Hi : ℝ) / SC := by simp only [s2Hi]; push_cast; rw [sub_div, div_self hSC.ne']; linarith
          have hA_hi : Afn u ≤ (aHi : ℝ) / SC := by
            have h2 := div_mul_le_cdiv (a := 49 * s2Hi) (b := s2Hi) (c := 100 * SC) (by decide)
            push_cast at h2; simp only [aHi, Afn]; push_cast; rw [add_div, div_self hSC.ne']
            have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1me_nn hs2_ge 2) (by norm_num : (0 : ℝ) ≤ 49 / 100)
            linarith [show ((49 : ℝ) * s2Hi / (100 * SC)) * (s2Hi / SC) = (49 / 100 : ℝ) * ((s2Hi : ℝ) / SC) ^ 2 by ring]
          have haHi_pos : (0 : ℝ) < (aHi : ℝ) / SC := lt_of_lt_of_le (by linarith [Afn_ge_one u]) hA_hi
          have hlogA : log (Afn u) ≤ (lA : ℝ) / SC := by
            have hlog_mono := log_le_log (by linarith [Afn_ge_one u]) hA_hi
            have haHi_R : (0 : ℝ) < aHi := by rw [div_pos_iff] at haHi_pos; rcases haHi_pos with ⟨h, _⟩ | ⟨_, h⟩; exact h; linarith
            have hle_inv : exp (-((lA : ℝ) / SC)) ≤ ((aHi : ℝ) / SC)⁻¹ := by
              refine le_trans (expNegHi_sound hlA0 hlAMax) ?_
              rw [inv_eq_one_div, div_div_eq_mul_div, one_mul, div_le_div_iff₀ hSC haHi_R]; exact_mod_cast hlAprod
            have hlog2 := log_le_log (exp_pos _) hle_inv
            rw [log_exp, log_inv] at hlog2; linarith
          have hw_ge : (1 - t) * ((w1 : ℝ) / SC) + t * ((w2 : ℝ) / SC) ≤ wfn u := by
            rw [show (w1 : ℝ) / SC = 2 * r1 - (lA : ℝ) / SC by simp [w1, r1]; ring,
              show (w2 : ℝ) / SC = 2 * r2 - (lA : ℝ) / SC by simp [w2, r2]; ring]
            unfold wfn; simp only [u]; linarith
          have hw12 : w1 < w2 := by simp only [w1, w2]; omega
          have hF1 := evalF_sound hw1 hFw1; have hF2 := evalF_sound (lt_trans hw1 hw12) hFw2
          have hF_lin : (1 - t) * ((f1Lo : ℝ) / SC) + t * ((f2Lo : ℝ) / SC) ≤ F (wfn u) := by
            have hsec := F_secant_le (div_pos (Int.cast_pos.mpr hw1) hSC) (div_lt_div_of_pos_right (Int.cast_lt.mpr hw12) hSC) ht0 ht1
            have hw_mid : 0 < (1 - t) * ((w1 : ℝ) / SC) + t * ((w2 : ℝ) / SC) := by
              have hw1R : (0 : ℝ) < (w1 : ℝ) / SC := div_pos (Int.cast_pos.mpr hw1) hSC
              have : (w1 : ℝ) / SC < (w2 : ℝ) / SC := div_lt_div_of_pos_right (Int.cast_lt.mpr hw12) hSC
              nlinarith
            have hmono := F_strictMono.monotoneOn hw_mid (wfn_pos hu_pos) hw_ge
            have hcomb := add_le_add (mul_le_mul_of_nonneg_left hF1.1 (sub_nonneg.mpr ht1)) (mul_le_mul_of_nonneg_left hF2.1 ht0)
            linarith
          have hf1_nn : (0 : ℝ) ≤ (f1Lo : ℝ) / SC := div_nonneg (by exact_mod_cast hfnn.1) hSC.le
          have hf2_nn : (0 : ℝ) ≤ (f2Lo : ℝ) / SC := div_nonneg (by exact_mod_cast hfnn.2) hSC.le
          have hcs := sqrt_concave (mul_nonneg haLo_nn hf1_nn) (mul_nonneg haLo_nn hf2_nn) ht0 ht1
          have hAF_ge : (1 - t) * (((aLo : ℝ) / SC) * ((f1Lo : ℝ) / SC)) + t * (((aLo : ℝ) / SC) * ((f2Lo : ℝ) / SC)) ≤ Afn u * F (wfn u) := by
            rw [show (1 - t) * (((aLo : ℝ) / SC) * ((f1Lo : ℝ) / SC)) + t * (((aLo : ℝ) / SC) * ((f2Lo : ℝ) / SC)) =
              ((aLo : ℝ) / SC) * ((1 - t) * ((f1Lo : ℝ) / SC) + t * ((f2Lo : ℝ) / SC)) by ring]
            exact mul_le_mul hA_lo hF_lin (add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hf1_nn) (mul_nonneg ht0 hf2_nn)) (by linarith [Afn_ge_one u])
          exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_int hg1 hsq1 haLo_nn hf1_nn) (sub_nonneg.mpr ht1))
            (mul_le_mul_of_nonneg_left (le_sqrt_of_sq_int hg2 hsq2 haLo_nn hf2_nn) ht0)) (le_trans hcs (sqrt_le_sqrt hAF_ge))
        · cases he

def checkCorner (fw1Lo fw2Lo w1 w2 fU fV gu gv u v : ℤ) : Bool :=
  let fuv := fw1Lo + fdiv ((fw2Lo - fw1Lo) * (u + v - w1)) (w2 - w1)
  let gp := fdiv (gu * gv) SC
  decide (42500 * fuv + 7500 * gp ≥ 40501 * (fU + fV))

lemma checkCorner_ineq {fw1Lo fw2Lo w1 w2 fU fV gu gv u v : ℤ}
    (hw : w1 < w2) (hc : checkCorner fw1Lo fw2Lo w1 w2 fU fV gu gv u v = true) :
    (40501 / 50000 : ℝ) * ((fU : ℝ) / SC + (fV : ℝ) / SC) ≤
      (17 / 20 : ℝ) * ((fw1Lo : ℝ) / SC + ((fw2Lo : ℝ) / SC - (fw1Lo : ℝ) / SC) *
        (((u : ℝ) / SC + (v : ℝ) / SC - (w1 : ℝ) / SC) / ((w2 : ℝ) / SC - (w1 : ℝ) / SC))) +
      (3 / 20 : ℝ) * (((gu : ℝ) / SC) * ((gv : ℝ) / SC)) := by
  have hSC := SC_pos
  simp only [checkCorner, decide_eq_true_eq] at hc
  have hR : (40501 : ℝ) * ((fU : ℝ) + fV) ≤
      42500 * (fw1Lo + fdiv ((fw2Lo - fw1Lo) * (u + v - w1)) (w2 - w1) : ℤ) +
      7500 * (fdiv (gu * gv) SC : ℤ) := by exact_mod_cast hc
  have hd1 := fdiv_le_div (a := (fw2Lo - fw1Lo) * (u + v - w1)) (b := w2 - w1) (by omega)
  have hd2 := fdiv_le_div (a := gu * gv) SC_pos_int
  push_cast at hR hd1 hd2
  have hne : (w2 : ℝ) - w1 ≠ 0 := by have : (w1 : ℝ) < w2 := Int.cast_lt.mpr hw; linarith
  have h1 := div_le_div_of_nonneg_right (show (40501 : ℝ) * ((fU : ℝ) + fV) ≤
      42500 * ((fw1Lo : ℝ) + ((fw2Lo : ℝ) - fw1Lo) * ((u : ℝ) + v - w1) / ((w2 : ℝ) - w1)) +
      7500 * ((gu : ℝ) * gv / SC) by linarith) hSC.le
  rw [show (40501 : ℝ) * ((fU : ℝ) + fV) / SC = 40501 * ((fU : ℝ) / SC + (fV : ℝ) / SC) by ring,
    show (42500 * ((fw1Lo : ℝ) + ((fw2Lo : ℝ) - fw1Lo) * ((u : ℝ) + v - w1) / ((w2 : ℝ) - w1)) +
      7500 * ((gu : ℝ) * gv / SC)) / SC =
      42500 * ((fw1Lo : ℝ) / SC + ((fw2Lo : ℝ) / SC - (fw1Lo : ℝ) / SC) *
        (((u : ℝ) / SC + (v : ℝ) / SC - (w1 : ℝ) / SC) / ((w2 : ℝ) / SC - (w1 : ℝ) / SC))) +
      7500 * (((gu : ℝ) / SC) * ((gv : ℝ) / SC)) by field_simp [hSC.ne', hne]] at h1
  linarith

lemma F_lin_upper {u1 u2 um fmHi fmpLo fmpHi : ℤ} {u lam : ℝ}
    (hu0 : 0 < u) (hum_pos : 0 < um) (hu12 : u1 < u2) (hum_eq : 2 * um = u1 + u2)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hu_eq : u = (1 - lam) * ((u1 : ℝ) / SC) + lam * ((u2 : ℝ) / SC))
    (hFm : F ((um : ℝ) / SC) ≤ (fmHi : ℝ) / SC)
    (hFmpLo : (fmpLo : ℝ) / SC ≤ Fp ((um : ℝ) / SC))
    (hFmpHi : Fp ((um : ℝ) / SC) ≤ (fmpHi : ℝ) / SC) :
    F u ≤ (1 - lam) * (((fmHi - fdiv (fmpLo * (u2 - um)) SC : ℤ) : ℝ) / SC) +
      lam * (((fmHi + cdiv (fmpHi * (u2 - um)) SC : ℤ) : ℝ) / SC) := by
  have hSC := SC_pos
  set r1 : ℝ := (u1 : ℝ) / SC; set r2 : ℝ := (u2 : ℝ) / SC; set du : ℤ := u2 - um
  have hr12 : r1 < r2 := div_lt_div_of_pos_right (Int.cast_lt.mpr hu12) hSC
  have hrm : (um : ℝ) / SC = (r1 + r2) / 2 := by
    have : (2 : ℝ) * um = (u1 : ℝ) + u2 := by exact_mod_cast hum_eq
    simp only [r1, r2]; field_simp [hSC.ne']; linarith
  have hdu : (du : ℝ) / SC = (r2 - r1) / 2 := by
    have : (2 : ℝ) * du = (u2 : ℝ) - u1 := by exact_mod_cast (by omega : 2 * du = u2 - u1)
    simp only [r1, r2]; field_simp [hSC.ne']; linarith
  have htan := F_le_tangent hu0 (div_pos (Int.cast_pos.mpr hum_pos) hSC)
  have hlin : F ((um : ℝ) / SC) + Fp ((um : ℝ) / SC) * (u - (um : ℝ) / SC) =
      (1 - lam) * (F ((um : ℝ) / SC) - Fp ((um : ℝ) / SC) * ((du : ℝ) / SC)) +
      lam * (F ((um : ℝ) / SC) + Fp ((um : ℝ) / SC) * ((du : ℝ) / SC)) := by rw [hu_eq, hrm, hdu]; ring
  have hdu0 : (0 : ℝ) ≤ (du : ℝ) / SC := by linarith
  have hf0 : F ((um : ℝ) / SC) - Fp ((um : ℝ) / SC) * ((du : ℝ) / SC) ≤
      ((fmHi - fdiv (fmpLo * du) SC : ℤ) : ℝ) / SC := by
    have h1 := fdiv_mul_div_le (a := fmpLo) (b := du) SC_pos_int
    push_cast; rw [sub_div]; linarith [mul_le_mul_of_nonneg_right hFmpLo hdu0]
  have hf1 : F ((um : ℝ) / SC) + Fp ((um : ℝ) / SC) * ((du : ℝ) / SC) ≤
      ((fmHi + cdiv (fmpHi * du) SC : ℤ) : ℝ) / SC := by
    have h1 := div_mul_le_cdiv (a := fmpHi) (b := du) SC_pos_int
    push_cast; rw [add_div]; linarith [mul_le_mul_of_nonneg_right hFmpHi hdu0]
  linarith [add_le_add (mul_le_mul_of_nonneg_left hf0 (sub_nonneg.mpr hlam1)) (mul_le_mul_of_nonneg_left hf1 hlam0)]

private lemma corner_quad_interp {L D u0 u1 v0 v1 g0 g1 k0 k1 r1 r2 q1 q2 w lam mu : ℝ}
    (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hm0 : 0 ≤ mu) (hm1 : mu ≤ 1)
    (h00 : (40501 / 50000 : ℝ) * (u0 + v0) ≤ (17 / 20 : ℝ) * (L + D * (r1 + q1 - w)) + (3 / 20 : ℝ) * (g0 * k0))
    (h01 : (40501 / 50000 : ℝ) * (u0 + v1) ≤ (17 / 20 : ℝ) * (L + D * (r1 + q2 - w)) + (3 / 20 : ℝ) * (g0 * k1))
    (h10 : (40501 / 50000 : ℝ) * (u1 + v0) ≤ (17 / 20 : ℝ) * (L + D * (r2 + q1 - w)) + (3 / 20 : ℝ) * (g1 * k0))
    (h11 : (40501 / 50000 : ℝ) * (u1 + v1) ≤ (17 / 20 : ℝ) * (L + D * (r2 + q2 - w)) + (3 / 20 : ℝ) * (g1 * k1)) :
    (40501 / 50000 : ℝ) * (((1 - lam) * u0 + lam * u1) + ((1 - mu) * v0 + mu * v1)) ≤
      (17 / 20 : ℝ) * (L + D * (((1 - lam) * r1 + lam * r2) + ((1 - mu) * q1 + mu * q2) - w)) +
      (3 / 20 : ℝ) * (((1 - lam) * g0 + lam * g1) * ((1 - mu) * k0 + mu * k1)) := by
  have hc := add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left h00 (mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hm1)))
      (mul_le_mul_of_nonneg_left h01 (mul_nonneg (sub_nonneg.mpr hl1) hm0)))
    (add_le_add (mul_le_mul_of_nonneg_left h10 (mul_nonneg hl0 (sub_nonneg.mpr hm1)))
      (mul_le_mul_of_nonneg_left h11 (mul_nonneg hl0 hm0)))
  rw [show (1 - lam) * (1 - mu) * ((40501 / 50000 : ℝ) * (u0 + v0)) +
      (1 - lam) * mu * ((40501 / 50000 : ℝ) * (u0 + v1)) +
      (lam * (1 - mu) * ((40501 / 50000 : ℝ) * (u1 + v0)) +
       lam * mu * ((40501 / 50000 : ℝ) * (u1 + v1))) =
      (40501 / 50000 : ℝ) * (((1 - lam) * u0 + lam * u1) + ((1 - mu) * v0 + mu * v1)) by ring] at hc
  exact le_trans hc (le_of_eq (by ring))

def checkLeaf (u1 u2 v1 v2 : ℤ) : Bool :=
  if decide (u1 ≤ 0) || decide (v1 ≤ 0) || decide (u1 ≥ u2) || decide (v1 ≥ v2) ||
     decide ((u1 + u2) % 2 ≠ 0) || decide ((v1 + v2) % 2 ≠ 0) then false
  else
    let um := fdiv (u1 + u2) 2; let vm := fdiv (v1 + v2) 2
    let w1 := u1 + v1; let w2 := u2 + v2
    match evalF w1, evalF w2, evalF um, evalF vm, evalG u1 u2, evalG v1 v2 with
    | some (fw1Lo, _, _, _), some (fw2Lo, _, _, _),
      some (_, fumHi, fumpLo, fumpHi), some (_, fvmHi, fvmpLo, fvmpHi),
      some (uG1, uG2), some (vG1, vG2) =>
      let du := u2 - um; let dv := v2 - vm
      let fu0 := fumHi - fdiv (fumpLo * du) SC; let fu1 := fumHi + cdiv (fumpHi * du) SC
      let fv0 := fvmHi - fdiv (fvmpLo * dv) SC; let fv1 := fvmHi + cdiv (fvmpHi * dv) SC
      checkCorner fw1Lo fw2Lo w1 w2 fu0 fv0 uG1 vG1 u1 v1 &&
      checkCorner fw1Lo fw2Lo w1 w2 fu0 fv1 uG1 vG2 u1 v2 &&
      checkCorner fw1Lo fw2Lo w1 w2 fu1 fv0 uG2 vG1 u2 v1 &&
      checkCorner fw1Lo fw2Lo w1 w2 fu1 fv1 uG2 vG2 u2 v2
    | _, _, _, _, _, _ => false

lemma checkLeaf_sound {u1 u2 v1 v2 : ℤ} (hc : checkLeaf u1 u2 v1 v2 = true) :
    ∀ u v : ℝ, 0 < v → v ≤ u →
      (u1 : ℝ) / SC ≤ u → u ≤ (u2 : ℝ) / SC →
      (v1 : ℝ) / SC ≤ v → v ≤ (v2 : ℝ) / SC →
      Ineq2UV u v := by
  intro u v hv0 hvu hu1 hu2 hv1 hv2
  have hSC := SC_pos
  unfold checkLeaf at hc; dsimp only at hc
  split at hc; · cases hc
  rename_i hbad
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_ne_iff] at hbad
  rcases hbad with ⟨⟨⟨⟨⟨hu1_pos, hv1_pos⟩, hu12⟩, hv12⟩, hueven⟩, hveven⟩
  set um := fdiv (u1 + u2) 2; set vm := fdiv (v1 + v2) 2
  set w1 := u1 + v1; set w2 := u2 + v2
  cases hFw1 : evalF w1 with | none => simp [hFw1] at hc | some b1 =>
  rcases b1 with ⟨fw1Lo, fw1Hi, fw1pLo, fw1pHi⟩
  cases hFw2 : evalF w2 with | none => simp [hFw1, hFw2] at hc | some b2 =>
  rcases b2 with ⟨fw2Lo, fw2Hi, fw2pLo, fw2pHi⟩
  cases hFum : evalF um with | none => simp [hFw1, hFw2, hFum] at hc | some b3 =>
  rcases b3 with ⟨fumLo, fumHi, fumpLo, fumpHi⟩
  cases hFvm : evalF vm with | none => simp [hFw1, hFw2, hFum, hFvm] at hc | some b4 =>
  rcases b4 with ⟨fvmLo, fvmHi, fvmpLo, fvmpHi⟩
  cases hGu : evalG u1 u2 with | none => simp [hFw1, hFw2, hFum, hFvm, hGu] at hc | some ug =>
  rcases ug with ⟨uG1, uG2⟩
  cases hGv : evalG v1 v2 with | none => simp [hFw1, hFw2, hFum, hFvm, hGu, hGv] at hc | some vg =>
  rcases vg with ⟨vG1, vG2⟩
  simp only [hFw1, hFw2, hFum, hFvm, hGu, hGv, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨hc00, hc01⟩, hc10⟩, hc11⟩
  have hum_eq : 2 * um = u1 + u2 := by change 2 * ((u1 + u2) / 2) = u1 + u2; omega
  have hvm_eq : 2 * vm = v1 + v2 := by change 2 * ((v1 + v2) / 2) = v1 + v2; omega
  have hum_pos : 0 < um := by omega
  have hvm_pos : 0 < vm := by omega
  have hw1_pos : 0 < w1 := by omega
  have hw12 : w1 < w2 := by omega
  have sFw1 := evalF_sound hw1_pos hFw1; have sFw2 := evalF_sound (lt_trans hw1_pos hw12) hFw2
  have sFum := evalF_sound hum_pos hFum; have sFvm := evalF_sound hvm_pos hFvm
  have sGu := evalG_sound hu1_pos hu12 hGu; have sGv := evalG_sound hv1_pos hv12 hGv
  set r1 : ℝ := (u1 : ℝ) / SC; set r2 : ℝ := (u2 : ℝ) / SC
  set q1 : ℝ := (v1 : ℝ) / SC; set q2 : ℝ := (v2 : ℝ) / SC
  have hr12 := div_lt_div_of_pos_right (Int.cast_lt.mpr hu12) hSC
  have hq12 := div_lt_div_of_pos_right (Int.cast_lt.mpr hv12) hSC
  set lam : ℝ := (u - r1) / (r2 - r1); set mu : ℝ := (v - q1) / (q2 - q1)
  have hlam0 : 0 ≤ lam := div_nonneg (by linarith) (by linarith)
  have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hmu0 : 0 ≤ mu := div_nonneg (by linarith) (by linarith)
  have hmu1 : mu ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hu_eq : u = (1 - lam) * r1 + lam * r2 := by simp only [lam]; field_simp [(show r2 - r1 ≠ 0 by linarith)]; ring
  have hv_eq : v = (1 - mu) * q1 + mu * q2 := by simp only [mu]; field_simp [(show q2 - q1 ≠ 0 by linarith)]; ring
  set du := u2 - um; set dv := v2 - vm
  set fu0 := fumHi - fdiv (fumpLo * du) SC; set fu1 := fumHi + cdiv (fumpHi * du) SC
  set fv0 := fvmHi - fdiv (fvmpLo * dv) SC; set fv1 := fvmHi + cdiv (fvmpHi * dv) SC
  have hFu_ub := F_lin_upper (lt_of_lt_of_le hv0 hvu) hum_pos hu12 hum_eq hlam0 hlam1 hu_eq sFum.2.1 sFum.2.2.1 sFum.2.2.2
  have hFv_ub := F_lin_upper hv0 hvm_pos hv12 hvm_eq hmu0 hmu1 hv_eq sFvm.2.1 sFvm.2.2.1 sFvm.2.2.2
  set tau : ℝ := (u + v - (w1 : ℝ) / SC) / ((w2 : ℝ) / SC - (w1 : ℝ) / SC)
  have hw1_eq : (w1 : ℝ) / SC = r1 + q1 := by simp only [w1, r1, q1]; push_cast; ring
  have hw2_eq : (w2 : ℝ) / SC = r2 + q2 := by simp only [w2, r2, q2]; push_cast; ring
  have htau0 : 0 ≤ tau := div_nonneg (by linarith [hw1_eq]) (by linarith [hw1_eq, hw2_eq])
  have htau1 : tau ≤ 1 := (div_le_one (by linarith [hw1_eq, hw2_eq])).mpr (by linarith [hw2_eq])
  have hFuv_lb : (fw1Lo : ℝ) / SC + ((fw2Lo : ℝ) / SC - (fw1Lo : ℝ) / SC) * tau ≤ F (u + v) := by
    have hsec := F_secant_le (div_pos (Int.cast_pos.mpr hw1_pos) hSC)
      (div_lt_div_of_pos_right (Int.cast_lt.mpr hw12) hSC) htau0 htau1
    rw [show (1 - tau) * ((w1 : ℝ) / SC) + tau * ((w2 : ℝ) / SC) = u + v by
      have hne : (w2 : ℝ) / SC - (w1 : ℝ) / SC ≠ 0 := by linarith [hw1_eq, hw2_eq]
      rw [show (1 - tau) * ((w1 : ℝ) / SC) + tau * ((w2 : ℝ) / SC) = (w1 : ℝ) / SC + tau * ((w2 : ℝ) / SC - (w1 : ℝ) / SC) by ring]
      simp only [tau]; rw [div_mul_cancel₀ _ hne]; ring] at hsec
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left sFw1.1 (sub_nonneg.mpr htau1)) (mul_le_mul_of_nonneg_left sFw2.1 htau0)
    linarith [show (1 - tau) * ((fw1Lo : ℝ) / SC) + tau * ((fw2Lo : ℝ) / SC) = (fw1Lo : ℝ) / SC + ((fw2Lo : ℝ) / SC - (fw1Lo : ℝ) / SC) * tau by ring]
  have hGu_lb := hu_eq ▸ sGu.2.2 lam hlam0 hlam1
  have hGv_lb := hv_eq ▸ sGv.2.2 mu hmu0 hmu1
  have hGuv_lb := mul_le_mul hGu_lb hGv_lb (add_nonneg (mul_nonneg (sub_nonneg.mpr hmu1) (div_nonneg (by exact_mod_cast sGv.1) hSC.le))
      (mul_nonneg hmu0 (div_nonneg (by exact_mod_cast sGv.2.1) hSC.le))) (sqrt_nonneg _)
  have h00 := checkCorner_ineq hw12 hc00; have h01 := checkCorner_ineq hw12 hc01
  have h10 := checkCorner_ineq hw12 hc10; have h11 := checkCorner_ineq hw12 hc11
  set L0 := (fw1Lo : ℝ) / SC; set D := ((fw2Lo : ℝ) / SC - L0) / ((w2 : ℝ) / SC - (w1 : ℝ) / SC)
  have hL : ∀ x : ℝ, L0 + ((fw2Lo : ℝ) / SC - L0) * ((x - (w1 : ℝ) / SC) / ((w2 : ℝ) / SC - (w1 : ℝ) / SC)) =
      L0 + D * (x - (w1 : ℝ) / SC) := fun x => by simp only [D]; ring
  simp only [hL] at h00 h01 h10 h11
  have hcomb := corner_quad_interp hlam0 hlam1 hmu0 hmu1 h00 h01 h10 h11
  rw [← hu_eq, ← hv_eq, ← show L0 + ((fw2Lo : ℝ) / SC - L0) * tau = L0 + D * (u + v - (w1 : ℝ) / SC) by
    rw [← hL (u + v)]] at hcomb
  unfold Ineq2UV; linarith

def checkBox : Nat → Int → Int → Int → Int → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, u1, u2, v1, v2 =>
    if u2 ≤ v1 then true
    else if u2 ≤ 10000000 && v2 ≤ 10000000 then true
    else if u1 + v1 ≥ 20 * SC then true
    else if !(u2 > 3 * u1 || v2 > 3 * v1) && checkLeaf u1 u2 v1 v2 then true
    else if (u2 - u1) * (v1 + v2) >= (v2 - v1) * (u1 + u2) then
      let m := fdiv (u1 + u2) 4 * 2
      decide (u1 < m) && decide (m < u2) &&
      checkBox fuel u1 m v1 v2 && checkBox fuel m u2 v1 v2
    else
      let m := fdiv (v1 + v2) 4 * 2
      decide (v1 < m) && decide (m < v2) &&
      checkBox fuel u1 u2 v1 m && checkBox fuel u1 u2 m v2

lemma checkBox_sound : ∀ (fuel : ℕ) (u1 u2 v1 v2 : ℤ),
    v1 < u2 → checkBox fuel u1 u2 v1 v2 = true →
    ∀ u v : ℝ, 0 < v → v ≤ u →
      (u1 : ℝ) / SC ≤ u → u ≤ (u2 : ℝ) / SC →
      (v1 : ℝ) / SC ≤ v → v ≤ (v2 : ℝ) / SC →
      Ineq2UV u v := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hc; cases hc
  | succ fuel ih =>
    intro u1 u2 v1 v2 hv1u2 hc u v hv0 hvu hu1 hu2 hv1 hv2
    unfold checkBox at hc
    split_ifs at hc with hdiag hcorn htail hleaf hsplit
    · omega
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcorn
      have hu_le : u ≤ 1 / 100 := by
        have : (u2 : ℝ) / SC ≤ 1 / 100 := by
          have : (u2 : ℝ) ≤ 10000000 := Int.cast_le.mpr hcorn.1
          rw [div_le_iff₀ SC_pos]; simp only [SC]; linarith
        linarith
      exact ineq2_corner hv0 hvu hu_le
    · have hsum : 20 ≤ u + v := by
        have h1 : (20 : ℝ) * SC ≤ (u1 : ℝ) + v1 := by exact_mod_cast htail
        have h2 : (20 : ℝ) ≤ (u1 : ℝ) / SC + (v1 : ℝ) / SC := by rw [← add_div, le_div_iff₀ SC_pos]; linarith
        linarith
      exact ineq2_tail (lt_of_lt_of_le hv0 hvu) hv0 hsum
    · simp only [Bool.and_eq_true] at hleaf
      exact checkLeaf_sound hleaf.2 u v hv0 hvu hu1 hu2 hv1 hv2
    · set m := fdiv (u1 + u2) 4 * 2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨_, hm2⟩, hl⟩, hr⟩
      rcases lt_or_ge u ((m : ℝ) / SC) with hlt | hge
      · have hvm : (v1 : ℝ) < m := by
          have : ((v1 : ℝ) / SC) < (m : ℝ) / SC := lt_of_le_of_lt (le_trans hv1 hvu) hlt
          rwa [div_lt_div_iff_of_pos_right SC_pos] at this
        exact ih u1 m v1 v2 (Int.cast_lt.mp hvm) hl u v hv0 hvu hu1 hlt.le hv1 hv2
      · exact ih m u2 v1 v2 hv1u2 hr u v hv0 hvu hge hu2 hv1 hv2
    · set m := fdiv (v1 + v2) 4 * 2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨⟨_, _⟩, hl⟩, hr⟩
      rcases le_or_gt v ((m : ℝ) / SC) with hle | hgt
      · exact ih u1 u2 v1 m hv1u2 hl u v hv0 hvu hu1 hu2 hv1 hle
      · have hmu : (m : ℝ) < u2 := by
          have : ((m : ℝ) / SC) < (u2 : ℝ) / SC := lt_of_lt_of_le (lt_of_lt_of_le hgt hvu) hu2
          rwa [div_lt_div_iff_of_pos_right SC_pos] at this
        exact ih u1 u2 m v2 (Int.cast_lt.mp hmu) hr u v hv0 hvu hu1 hu2 hgt.le hv2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem cert_ok : checkBox 32 200000 20000000000 200000 20000000000 = true := rfl

-- ============================================================================
-- SECTION 5: Finite Shannon Entropy, Factored OR-Convolution, & Main Theorem
-- ============================================================================

noncomputable def H {α : Type*} [Fintype α] (P : α → ℝ) : ℝ :=
  ∑ x : α, -P x * log (P x)

lemma H_le_log_card {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (P : α → ℝ)
    (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) (hsupp : ∀ x, x ∉ B → P x = 0) (hB : B.Nonempty) :
    H P ≤ log (#B : ℝ) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hstep : ∀ x ∈ B, -P x * log (P x) - P x * log (#B : ℝ) ≤ 1 / (#B : ℝ) - P x := by
    intro x _
    rcases (hP0 x).eq_or_lt with hxz | hxp
    · rw [← hxz]; simp
    · have hle := log_le_sub_one_of_pos (div_pos one_pos (mul_pos hBpos hxp))
      rw [log_div one_ne_zero (mul_pos hBpos hxp).ne', log_one, zero_sub, log_mul hBpos.ne' hxp.ne'] at hle
      have hmul := mul_le_mul_of_nonneg_left hle hxp.le
      have : P x * (1 / ((#B : ℝ) * P x) - 1) = 1 / (#B : ℝ) - P x := by field_simp [hBpos.ne', hxp.ne']
      linarith
  have hsumB : ∑ x ∈ B, P x = 1 := by rw [← hP1]; exact sum_subset (subset_univ B) fun x _ hx => hsupp x hx
  have hHB : H P = ∑ x ∈ B, -P x * log (P x) := by
    unfold H; symm; exact sum_subset (subset_univ B) fun x _ hx => by simp [hsupp x hx]
  have htot := sum_le_sum hstep
  rw [sum_sub_distrib, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, hsumB] at htot
  have hcard : (#B : ℝ) * (1 / (#B : ℝ)) = 1 := by field_simp [hBpos.ne']
  rw [← hHB, one_mul, hcard] at htot; linarith

lemma H_unif {α : Type*} [Fintype α] [DecidableEq α] (B : Finset α) (hB : B.Nonempty) :
    H (fun x => if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0) = log (#B : ℝ) := by
  have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hB.card_pos
  unfold H
  have hsplit : ∑ x : α, -(if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0) * log (if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0) =
      ∑ x ∈ B, -((1 : ℝ) / (#B : ℝ)) * log ((1 : ℝ) / (#B : ℝ)) := by
    rw [← sum_subset (subset_univ B) fun x _ hx => by simp [hx]]
    exact sum_congr rfl fun x hx => by simp [hx]
  rw [hsplit, sum_const, nsmul_eq_mul, one_div, log_inv]; field_simp [hBpos.ne']

lemma pair_entropy_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -a * log a - b * log b = -(a + b) * log (a + b) + (a + b) * h (a / (a + b)) := by
  rcases (add_nonneg ha hb).eq_or_lt with habz | habp
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0, h_zero]
  · unfold h
    have h1 : 1 - a / (a + b) = b / (a + b) := by field_simp [habp.ne']; ring
    rw [h1]
    have hta : a * log (a / (a + b)) = a * log a - a * log (a + b) := by
      rcases ha.eq_or_lt with rfl | hap
      · simp
      · rw [log_div hap.ne' habp.ne']; ring
    have htb : b * log (b / (a + b)) = b * log b - b * log (a + b) := by
      rcases hb.eq_or_lt with rfl | hbp
      · simp
      · rw [log_div hbp.ne' habp.ne']; ring
    have hmul : (a + b) * (-(a / (a + b)) * log (a / (a + b)) - b / (a + b) * log (b / (a + b))) =
        -a * log (a / (a + b)) - b * log (b / (a + b)) := by field_simp [habp.ne']
    rw [hmul]; linarith

def consEquiv (n : ℕ) : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, Fin.tail x)
  left_inv p := by ext <;> simp
  right_inv x := by funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

lemma cons_inj {n : ℕ} {a b : Bool} {u v : Fin n → Bool}
    (h : (Fin.cons a u : Fin (n + 1) → Bool) = Fin.cons b v) : a = b ∧ u = v :=
  ⟨by simpa using congrArg (fun f => f 0) h, by simpa using congrArg Fin.tail h⟩

lemma H_succ_eq {n : ℕ} (W : (Fin (n + 1) → Bool) → ℝ) (hW0 : ∀ x, 0 ≤ W x) :
    H W = H (fun x' => W (Fin.cons false x') + W (Fin.cons true x')) +
      ∑ x' : Fin n → Bool, (W (Fin.cons false x') + W (Fin.cons true x')) *
        h (W (Fin.cons true x') / (W (Fin.cons false x') + W (Fin.cons true x'))) := by
  unfold H; rw [← Equiv.sum_comp (consEquiv n)]
  simp only [consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type_right, Fintype.sum_bool, ← sum_add_distrib]
  refine sum_congr rfl fun x' _ => ?_
  have h1 := pair_entropy_eq (hW0 (Fin.cons true x')) (hW0 (Fin.cons false x'))
  rw [show W (Fin.cons true x') + W (Fin.cons false x') = W (Fin.cons false x') + W (Fin.cons true x') by ring] at h1
  linarith

def orVec {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool := fun k => a k || b k

lemma orVec_cons {n : ℕ} (ba bb : Bool) (a b : Fin n → Bool) :
    orVec (Fin.cons ba a) (Fin.cons bb b) = Fin.cons (ba || bb) (orVec a b) := by
  funext i; refine Fin.cases ?_ ?_ i <;> simp [orVec]

lemma orVec_split {n : ℕ} (a b : Fin (n + 1) → Bool) :
    orVec a b = Fin.cons (a 0 || b 0) (orVec (Fin.tail a) (Fin.tail b)) := by
  have ha := ((consEquiv n).right_inv a).symm
  have hb := ((consEquiv n).right_inv b).symm
  conv_lhs => rw [ha, hb]
  exact orVec_cons (a 0) (b 0) (Fin.tail a) (Fin.tail b)

lemma sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    (∑ u : ι, a u) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ u : ι, a u ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset ι) (fun _ => (1 : ℝ)) a

noncomputable def orDist {n : ℕ} (J : (Fin n → Bool) → (Fin n → Bool) → ℝ) (z : Fin n → Bool) : ℝ :=
  ∑ a, ∑ b, if orVec a b = z then J a b else 0

lemma orDist_nonneg {n : ℕ} {J : (Fin n → Bool) → (Fin n → Bool) → ℝ} (hJ : ∀ a b, 0 ≤ J a b) (z : Fin n → Bool) :
    0 ≤ orDist J z :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => by split_ifs <;> [exact hJ a b; exact le_rfl]

lemma orDist_sum {n : ℕ} {J : (Fin n → Bool) → (Fin n → Bool) → ℝ} (hsum : ∑ a, ∑ b, J a b = 1) :
    ∑ z, orDist J z = 1 := by
  simp only [orDist]; rw [sum_comm]
  have h1 : ∀ a, ∑ z, ∑ b, (if orVec a b = z then J a b else 0) = ∑ b, J a b := fun a => by
    rw [sum_comm]; simp
  simp_rw [h1]; exact hsum

lemma orDist_supp {n : ℕ} {B : Finset (Fin n → Bool)} (hBor : ∀ a ∈ B, ∀ b ∈ B, orVec a b ∈ B)
    {J : (Fin n → Bool) → (Fin n → Bool) → ℝ} (hJ : ∀ a b, (a ∉ B ∨ b ∉ B) → J a b = 0)
    (z : Fin n → Bool) (hz : z ∉ B) : orDist J z = 0 := by
  apply sum_eq_zero; intro a _; apply sum_eq_zero; intro b _
  split_ifs with hor
  · by_cases ha : a ∈ B
    · by_cases hb : b ∈ B
      · exact absurd (hor ▸ hBor a ha b hb) hz
      · exact hJ a b (Or.inr hb)
    · exact hJ a b (Or.inl ha)
  · rfl

private lemma sum_cons_split {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, g x = ∑ x', (g (Fin.cons false x') + g (Fin.cons true x')) := by
  rw [← Equiv.sum_comp (consEquiv n)]
  simp only [consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type_right, Fintype.sum_bool]
  exact sum_congr rfl fun _ _ => add_comm _ _

lemma H_orDist_step {n : ℕ}
    (J : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ)
    (J₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (q : (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hJ0 : ∀ a b, 0 ≤ J a b) (hJ₀0 : ∀ a' b', 0 ≤ J₀ a' b')
    (hq0 : ∀ a' b', 0 ≤ q a' b') (hq1 : ∀ a' b', q a' b' ≤ 1)
    (hmarg : ∀ a' b', ∑ ba : Bool, ∑ bb : Bool, J (Fin.cons ba a') (Fin.cons bb b') = J₀ a' b')
    (hff : ∀ a' b', J (Fin.cons false a') (Fin.cons false b') = J₀ a' b' * q a' b') :
    ∑ a', ∑ b', J₀ a' b' * h (q a' b') ≤ H (orDist J) - H (orDist J₀) := by
  have hmarg_z : ∀ z', orDist J (Fin.cons false z') + orDist J (Fin.cons true z') = orDist J₀ z' := by
    intro z'; simp only [orDist]; rw [← sum_add_distrib]
    have hinner : ∀ a : Fin (n + 1) → Bool,
        (∑ b, if orVec a b = Fin.cons false z' then J a b else 0) +
        (∑ b, if orVec a b = Fin.cons true z' then J a b else 0) =
        ∑ b, if orVec (Fin.tail a) (Fin.tail b) = z' then J a b else 0 := fun a => by
      rw [← sum_add_distrib]; refine sum_congr rfl fun b _ => ?_
      rw [orVec_split a b]
      by_cases ht : orVec (Fin.tail a) (Fin.tail b) = z'
      · rw [ht]; cases a 0 || b 0 <;> simp
      · have h1 : (Fin.cons (a 0 || b 0) (orVec (Fin.tail a) (Fin.tail b)) : Fin (n + 1) → Bool) ≠ Fin.cons false z' :=
          fun h => ht (cons_inj h).2
        have h2 : (Fin.cons (a 0 || b 0) (orVec (Fin.tail a) (Fin.tail b)) : Fin (n + 1) → Bool) ≠ Fin.cons true z' :=
          fun h => ht (cons_inj h).2
        simp [ht, h1, h2]
    simp_rw [hinner, sum_cons_split]; simp only [Fin.tail_cons]
    refine sum_congr rfl fun a' _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun b' _ => ?_
    split_ifs
    · have := hmarg a' b'; simp only [Fintype.sum_bool] at this; linarith
    · ring
  have hfalse_z : ∀ z', orDist J (Fin.cons false z') =
      ∑ a', ∑ b', if orVec a' b' = z' then J₀ a' b' * q a' b' else 0 := by
    intro z'; simp only [orDist]
    rw [sum_cons_split]; refine sum_congr rfl fun a' _ => ?_
    simp_rw [sum_cons_split, orVec_cons]
    rw [← sum_add_distrib]; refine sum_congr rfl fun b' _ => ?_
    have hne : (Fin.cons true (orVec a' b') : Fin (n + 1) → Bool) ≠ Fin.cons false z' := fun h => Bool.noConfusion (cons_inj h).1
    have hiff : ((Fin.cons false (orVec a' b') : Fin (n + 1) → Bool) = Fin.cons false z') ↔ orVec a' b' = z' :=
      ⟨fun h => (cons_inj h).2, fun h => by rw [h]⟩
    simp [hne, hiff, hff]
  have hHJ := H_succ_eq (orDist J) (orDist_nonneg hJ0)
  have h1 : (fun z' => orDist J (Fin.cons false z') + orDist J (Fin.cons true z')) = orDist J₀ := funext hmarg_z
  rw [h1] at hHJ; simp_rw [hmarg_z] at hHJ
  have hsym : ∀ z', orDist J₀ z' * h (orDist J (Fin.cons true z') / orDist J₀ z') =
      orDist J₀ z' * h (orDist J (Fin.cons false z') / orDist J₀ z') := fun z' => by
    by_cases hz : orDist J₀ z' = 0
    · simp [hz]
    · have heq : orDist J (Fin.cons true z') / orDist J₀ z' = 1 - orDist J (Fin.cons false z') / orDist J₀ z' := by
        have := hmarg_z z'; field_simp [hz]; linarith
      rw [heq, h_symm]
  simp_rw [hsym] at hHJ
  have hpart : ∑ a', ∑ b', J₀ a' b' * h (q a' b') =
      ∑ z' : Fin n → Bool, ∑ p : (Fin n → Bool) × (Fin n → Bool),
        (if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0) * h (q p.1 p.2) := by
    symm; simp only [Fintype.sum_prod_type]; rw [sum_comm]
    refine sum_congr rfl fun a' _ => ?_; rw [sum_comm]
    refine sum_congr rfl fun b' _ => ?_; simp [ite_mul, zero_mul]
  have hdiff : H (orDist J) - H (orDist J₀) = ∑ z', orDist J₀ z' * h (orDist J (Fin.cons false z') / orDist J₀ z') := by
    linarith
  rw [hdiff, hpart]
  refine sum_le_sum fun z' _ => ?_
  have hj := sum_mul_h_le_weighted univ
    (fun p : (Fin n → Bool) × (Fin n → Bool) => if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0)
    (fun p => q p.1 p.2)
    (fun p _ => by split_ifs <;> [exact hJ₀0 _ _; exact le_rfl]) (fun p _ => hq0 _ _) (fun p _ => hq1 _ _)
  have hW : (∑ p : (Fin n → Bool) × (Fin n → Bool), if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0) = orDist J₀ z' := by
    simp [Fintype.sum_prod_type, orDist]
  have hN : (∑ p : (Fin n → Bool) × (Fin n → Bool),
      (if orVec p.1 p.2 = z' then J₀ p.1 p.2 else 0) * q p.1 p.2) = orDist J (Fin.cons false z') := by
    rw [hfalse_z]; simp only [Fintype.sum_prod_type]; refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => by split_ifs <;> ring
  rw [hW, hN] at hj; exact hj

lemma Ineq2ST_of_box (hcert : checkBox 32 200000 20000000000 200000 20000000000 = true) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (40501 / 50000 : ℝ) * ((1 - t) * h s + (1 - s) * h t) ≤
        (17 / 20 : ℝ) * h ((1 - s) * (1 - t)) + (3 / 20 : ℝ) * gfn s * gfn t := by
  have hall_uv : ∀ u v : ℝ, 0 < v → v ≤ u → Ineq2UV u v := by
    intro u v hv0 hvu
    by_cases htail : 20 ≤ u + v
    · exact ineq2_tail (lt_of_lt_of_le hv0 hvu) hv0 htail
    · by_cases hcorn : u ≤ 1 / 100
      · exact ineq2_corner hv0 hvu hcorn
      · by_cases hstrip : v ≤ 1 / 5000
        · exact ineq2_strip hv0 hstrip (le_of_not_ge hcorn)
        · have hv1 : (200000 : ℝ) / SC ≤ v := by have : (1 / 5000 : ℝ) < v := not_le.mp hstrip; simp only [SC]; norm_num at *; linarith
          have hu1 : (200000 : ℝ) / SC ≤ u := le_trans hv1 hvu
          have hu2 : u ≤ (20000000000 : ℝ) / SC := by simp only [SC]; norm_num; linarith
          have hv2 : v ≤ (20000000000 : ℝ) / SC := by simp only [SC]; norm_num; linarith
          exact checkBox_sound 32 200000 20000000000 200000 20000000000 (by decide) hcert u v hv0 hvu hu1 hu2 hv1 hv2
  intro s t hs0 hs1 ht0 ht1
  rcases hs1.eq_or_lt with rfl | hs1'; · simp [h_one, gfn, pfn, f, h_zero]
  rcases ht1.eq_or_lt with rfl | ht1'; · simp [h_one, gfn, pfn, f, h_zero]
  rcases hs0.eq_or_lt with rfl | hs0'
  · simp only [sub_zero, one_mul, h_zero, mul_zero, zero_add, h_symm]
    have hh := h_nonneg ht0 ht1
    have hg : 0 ≤ (3 / 20 : ℝ) * gfn 0 * gfn t := mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (sqrt_nonneg _)
    linarith
  rcases ht0.eq_or_lt with rfl | ht0'
  · simp only [sub_zero, one_mul, mul_one, h_zero, mul_zero, add_zero, h_symm]
    have hh := h_nonneg hs0 hs1
    have hg : 0 ≤ (3 / 20 : ℝ) * gfn s * gfn 0 := mul_nonneg (mul_nonneg (by norm_num) (sqrt_nonneg _)) (sqrt_nonneg _)
    linarith
  set u := -log (1 - s); set v := -log (1 - t)
  have h1s : 0 < 1 - s := by linarith
  have h1t : 0 < 1 - t := by linarith
  have hu0 : 0 < u := by have := log_neg h1s (by linarith); linarith
  have hv0 : 0 < v := by have := log_neg h1t (by linarith); linarith
  have hexpu : exp (-u) = 1 - s := by simp [u, exp_log h1s]
  have hexpv : exp (-v) = 1 - t := by simp [v, exp_log h1t]
  have huv_ineq : Ineq2UV u v := by
    rcases le_total v u with hvu | huv
    · exact hall_uv u v hv0 hvu
    · have := hall_uv v u hu0 huv; unfold Ineq2UV at this ⊢
      rw [add_comm v u, show (3 / 20 : ℝ) * Gfn v * Gfn u = (3 / 20 : ℝ) * Gfn u * Gfn v by ring] at this; linarith
  unfold Ineq2UV at huv_ineq
  rw [F_eq_h_div, hexpu, h_symm, F_eq_h_div, hexpv, h_symm, F_eq_h_div, neg_add, exp_add, hexpu, hexpv,
      Gfn_eq_g_div hu0, hexpu, sub_sub_cancel, Gfn_eq_g_div hv0, hexpv, sub_sub_cancel] at huv_ineq
  have hmul := mul_le_mul_of_nonneg_left huv_ineq (mul_pos h1s h1t).le
  have hl : (1 - s) * (1 - t) * ((40501 / 50000 : ℝ) * (h s / (1 - s) + h t / (1 - t))) =
      (40501 / 50000 : ℝ) * ((1 - t) * h s + (1 - s) * h t) := by field_simp [h1s.ne', h1t.ne']
  have hr : (1 - s) * (1 - t) * ((17 / 20 : ℝ) * (h ((1 - s) * (1 - t)) / ((1 - s) * (1 - t))) +
      (3 / 20 : ℝ) * (gfn s / (1 - s)) * (gfn t / (1 - t))) =
      (17 / 20 : ℝ) * h ((1 - s) * (1 - t)) + (3 / 20 : ℝ) * gfn s * gfn t := by field_simp [h1s.ne', h1t.ne']
  linarith

lemma master_coupling_induction
    (hineq2 : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      (40501 / 50000 : ℝ) * ((1 - t) * h s + (1 - s) * h t) ≤
        (17 / 20 : ℝ) * h ((1 - s) * (1 - t)) + (3 / 20 : ℝ) * gfn s * gfn t) :
    ∀ (n : ℕ) (P : (Fin n → Bool) → ℝ),
      (∀ x, 0 ≤ P x) → (∑ x, P x = 1) →
      (∀ k : Fin n, ∑ x, (if x k = true then P x else 0) ≤ 38273 / 100000) →
      ∃ Q : (Fin n → Bool) → (Fin n → Bool) → ℝ,
        (∀ u x, 0 ≤ Q u x) ∧ (∀ u, ∑ x, Q u x = 1) ∧ (∀ u x, P x = 0 → Q u x = 0) ∧
        (∀ x, (∑ u, Q u x) / ((2 ^ n : ℕ) : ℝ) = P x) ∧
        (2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ)) * H P ≤
          (17 / 20 : ℝ) * H (orDist fun a b => P a * P b) +
          (3 / 20 : ℝ) * H (orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro P hP0 hP1 _
    refine ⟨fun _ x => P x, fun _ x => hP0 x, fun _ => hP1, fun _ _ hx => hx, fun x => by simp, ?_⟩
    have huniq : ∀ x : Fin 0 → Bool, x = Fin.elim0 := fun x => funext fun i => Fin.elim0 i
    have hP_one : P Fin.elim0 = 1 := by rw [← hP1, Fintype.sum_unique]; rfl
    have hHz : ∀ f : (Fin 0 → Bool) → ℝ, f Fin.elim0 = 1 → H f = 0 := fun f hf => by
      simp [H, show ∀ x, f x = 1 from fun x => by rw [huniq x, hf]]
    have hHP := hHz P hP_one
    have hH1 := hHz (orDist fun a b : Fin 0 → Bool => P a * P b) (by simp [orDist, huniq, hP_one])
    have hH2 := hHz (orDist fun a b : Fin 0 → Bool => (∑ _u : Fin 0 → Bool, P a * P b) / ((2 ^ 0 : ℕ) : ℝ)) (by simp [orDist, huniq, hP_one])
    rw [hHP, hH1, hH2]; norm_num
  | succ n ih =>
    intro P hP0 hP1 hmarg
    let P₀ : (Fin n → Bool) → ℝ := fun x' => P (Fin.cons false x') + P (Fin.cons true x')
    have hP₀0 : ∀ x', 0 ≤ P₀ x' := fun x' => add_nonneg (hP0 _) (hP0 _)
    have hP₀1 : ∑ x', P₀ x' = 1 := by rw [← hP1, sum_cons_split]
    have hmarg₀ : ∀ k : Fin n, ∑ x', (if x' k = true then P₀ x' else 0) ≤ 38273 / 100000 := fun k => by
      have hk := hmarg k.succ
      rw [sum_cons_split] at hk
      simp only [Fin.cons_succ] at hk
      have heq : ∑ x', ((if x' k = true then P (Fin.cons false x') else 0) + (if x' k = true then P (Fin.cons true x') else 0)) =
          ∑ x', (if x' k = true then P₀ x' else 0) := sum_congr rfl fun x' _ => by simp only [P₀]; split_ifs <;> ring
      linarith
    obtain ⟨Q₀, hQ₀0, hQ₀1, hQ₀supp, hQ₀avg, hIH⟩ := ih P₀ hP₀0 hP₀1 hmarg₀
    let s : (Fin n → Bool) → ℝ := fun x' => if P₀ x' = 0 then 0 else P (Fin.cons true x') / P₀ x'
    have hs0 : ∀ x', 0 ≤ s x' := fun x' => by simp only [s]; split_ifs with h; exact le_rfl; exact div_nonneg (hP0 _) (hP₀0 x')
    have hs1 : ∀ x', s x' ≤ 1 := fun x' => by
      simp only [s]; split_ifs with h
      · norm_num
      · rw [div_le_one (lt_of_le_of_ne (hP₀0 x') (Ne.symm h))]; simp only [P₀]; linarith [hP0 (Fin.cons false x')]
    have hP_true : ∀ x', P (Fin.cons true x') = P₀ x' * s x' := fun x' => by
      simp only [s]; split_ifs with h
      · have : P (Fin.cons true x') = 0 := by
          have := hP0 (Fin.cons false x'); have := hP0 (Fin.cons true x')
          simp only [P₀] at h; linarith
        simp [h, this]
      · field_simp [h]
    have hP_false : ∀ x', P (Fin.cons false x') = P₀ x' * (1 - s x') := fun x' => by
      have := hP_true x'; simp only [P₀] at this ⊢; linarith
    let kStep (σ b : Bool) (r : ℝ) : ℝ :=
      match σ, b with
      | true, false => (1 - r) + f r | true, true => r - f r
      | false, false => (1 - r) - f r | false, true => r + f r
    let Q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ :=
      fun u x => Q₀ (Fin.tail u) (Fin.tail x) * kStep (u 0) (x 0) (s (Fin.tail x))
    have hkStep_nn : ∀ σ b r, 0 ≤ r → r ≤ 1 → 0 ≤ kStep σ b r := fun σ b r hr0 hr1 => by
      have := f_bounds hr0 hr1; cases σ <;> cases b <;> simp only [kStep] <;> linarith
    have hkStep_sum : ∀ σ r, kStep σ false r + kStep σ true r = 1 := fun σ r => by cases σ <;> simp [kStep]
    have hQ0 : ∀ u x, 0 ≤ Q u x := fun u x => mul_nonneg (hQ₀0 _ _) (hkStep_nn _ _ _ (hs0 _) (hs1 _))
    have hQ1 : ∀ u, ∑ x, Q u x = 1 := fun u => by
      rw [sum_cons_split]
      simp only [Q, Fin.cons_zero, Fin.tail_cons]
      have : ∀ x', Q₀ (Fin.tail u) x' * kStep (u 0) false (s x') + Q₀ (Fin.tail u) x' * kStep (u 0) true (s x') =
          Q₀ (Fin.tail u) x' := fun x' => by rw [← mul_add, hkStep_sum, mul_one]
      simp_rw [this, hQ₀1]
    set c2 : ℝ := ((2 ^ n : ℕ) : ℝ)
    have hc2 : ((2 ^ (n + 1) : ℕ) : ℝ) = c2 * 2 := by rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    have hQsupp : ∀ u x, P x = 0 → Q u x = 0 := fun u x hx => by
      rw [show x = Fin.cons (x 0) (Fin.tail x) from (consEquiv n).right_inv x |>.symm] at hx; simp only [Q]
      by_cases hP0z : P₀ (Fin.tail x) = 0
      · rw [hQ₀supp _ _ hP0z, zero_mul]
      · cases hb : x 0 <;> rw [hb] at hx
        · have : s (Fin.tail x) = 1 := by
            rcases mul_eq_zero.mp (hx ▸ hP_false (Fin.tail x)).symm with h1 | h2; exact absurd h1 hP0z; linarith
          rw [this]; cases u 0 <;> simp [kStep, f]
        · have : s (Fin.tail x) = 0 := by
            rcases mul_eq_zero.mp (hx ▸ hP_true (Fin.tail x)).symm with h1 | h2; exact absurd h1 hP0z; exact h2
          rw [this]; cases u 0 <;> simp [kStep, f]
    have hQavg : ∀ x, (∑ u, Q u x) / c2 / 2 = P x := fun x => by
      have hx_cons : x = Fin.cons (x 0) (Fin.tail x) := (consEquiv n).right_inv x |>.symm
      rw [sum_cons_split]; simp only [Q, Fin.cons_zero, Fin.tail_cons]
      have hfac : ∑ u', (Q₀ u' (Fin.tail x) * kStep false (x 0) (s (Fin.tail x)) +
          Q₀ u' (Fin.tail x) * kStep true (x 0) (s (Fin.tail x))) =
          (∑ u', Q₀ u' (Fin.tail x)) * (kStep false (x 0) (s (Fin.tail x)) + kStep true (x 0) (s (Fin.tail x))) := by
        rw [sum_mul]; exact sum_congr rfl fun u' _ => by ring
      rw [hfac, show ((∑ u', Q₀ u' (Fin.tail x)) * (kStep false (x 0) (s (Fin.tail x)) + kStep true (x 0) (s (Fin.tail x)))) / c2 / 2 =
          ((∑ u', Q₀ u' (Fin.tail x)) / c2) * ((kStep false (x 0) (s (Fin.tail x)) + kStep true (x 0) (s (Fin.tail x))) / 2) by ring, hQ₀avg]
      conv_rhs => rw [hx_cons]
      cases x 0 <;> simp only [kStep, hP_false, hP_true] <;> ring
    have hQavg' : ∀ x, (∑ u, Q u x) / ((2 ^ (n + 1) : ℕ) : ℝ) = P x := fun x => by
      rw [hc2, ← div_div]; exact hQavg x
    refine ⟨Q, hQ0, hQ1, hQsupp, hQavg', ?_⟩
    let J_ind : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ := fun a b => P a * P b
    let J_ind₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun a' b' => P₀ a' * P₀ b'
    let J_ex5 : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) → ℝ := fun a b => (∑ u, Q u a * Q u b) / (c2 * 2)
    let J_ex5₀ : (Fin n → Bool) → (Fin n → Bool) → ℝ := fun a' b' => (∑ u', Q₀ u' a' * Q₀ u' b') / c2
    have hHind_step := H_orDist_step J_ind J_ind₀ (fun a' b' => (1 - s a') * (1 - s b'))
      (fun a b => mul_nonneg (hP0 a) (hP0 b)) (fun a' b' => mul_nonneg (hP₀0 a') (hP₀0 b'))
      (fun a' b' => mul_nonneg (by linarith [hs1 a']) (by linarith [hs1 b']))
      (fun a' b' => by nlinarith [hs0 a', hs1 a', hs0 b', hs1 b'])
      (fun a' b' => by simp [J_ind, J_ind₀, P₀]; ring)
      (fun a' b' => by simp [J_ind, J_ind₀, hP_false]; ring)
    have hHex5_step_aux := H_orDist_step J_ex5 J_ex5₀ (fun a' b' => pfn (s a') (s b'))
      (fun a b => div_nonneg (sum_nonneg fun u _ => mul_nonneg (hQ0 u a) (hQ0 u b)) (by positivity))
      (fun a' b' => div_nonneg (sum_nonneg fun u' _ => mul_nonneg (hQ₀0 u' a') (hQ₀0 u' b')) (by positivity))
      (fun a' b' => by rw [pfn_eq]; have := hs0 a'; have := hs1 a'; have := hs0 b'; have := hs1 b'; positivity)
      (fun a' b' => by have := f_bounds (hs0 a') (hs1 a'); have := f_bounds (hs0 b') (hs1 b'); unfold pfn; nlinarith [hs0 a', hs1 a', hs0 b', hs1 b'])
      (fun a' b' => by
        simp only [J_ex5, J_ex5₀, Fintype.sum_bool, ← sum_div, ← sum_add_distrib]
        rw [sum_cons_split]; simp only [Q, Fin.cons_zero, Fin.tail_cons, kStep]
        rw [show (∑ x, _) = 2 * ∑ u', Q₀ u' a' * Q₀ u' b' by rw [mul_sum]; exact sum_congr rfl fun u' _ => by ring]
        field_simp)
      (fun a' b' => by
        simp only [J_ex5, J_ex5₀]
        rw [sum_cons_split]; simp only [Q, Fin.cons_zero, Fin.tail_cons, kStep]
        rw [show (∑ x, _) = 2 * (∑ u', Q₀ u' a' * Q₀ u' b') * pfn (s a') (s b') by
          rw [mul_sum, sum_mul]; exact sum_congr rfl fun u' _ => by simp only [pfn]; ring]
        field_simp)
    have hstep2 : (∑ u', (∑ a', Q₀ u' a' * gfn (s a')) ^ 2) / c2 ≤ ∑ a', ∑ b', J_ex5₀ a' b' * h (pfn (s a') (s b')) := by
      have hcomm : ∑ a', ∑ b', J_ex5₀ a' b' * h (pfn (s a') (s b')) =
          (∑ u', ∑ a', ∑ b', Q₀ u' a' * Q₀ u' b' * h (pfn (s a') (s b'))) / c2 := by
        simp only [J_ex5₀, div_mul_eq_mul_div, ← sum_div, sum_mul]; congr 1
        exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
      rw [hcomm]; refine div_le_div_of_nonneg_right (sum_le_sum fun u' _ => ?_) (by positivity)
      rw [sq, sum_mul_sum]; refine sum_le_sum fun a' _ => sum_le_sum fun b' _ => ?_
      rw [show Q₀ u' a' * gfn (s a') * (Q₀ u' b' * gfn (s b')) = (Q₀ u' a' * Q₀ u' b') * (gfn (s a') * gfn (s b')) by ring]
      exact mul_le_mul_of_nonneg_left (ineq1_log_submod (hs0 a') (hs1 a') (hs0 b') (hs1 b')) (mul_nonneg (hQ₀0 _ _) (hQ₀0 _ _))
    have hstep3 : ∑ a', ∑ b', P₀ a' * P₀ b' * (gfn (s a') * gfn (s b')) ≤ (∑ u', (∑ a', Q₀ u' a' * gfn (s a')) ^ 2) / c2 := by
      have hcs := sq_sum_le_card_mul_sum_sq (fun u' : Fin n → Bool => ∑ a', Q₀ u' a' * gfn (s a'))
      have h2p : (0 : ℝ) < c2 := by positivity
      rw [show (Fintype.card (Fin n → Bool) : ℝ) = c2 by simp [c2],
        show ∑ u', ∑ a', Q₀ u' a' * gfn (s a') = c2 * ∑ a', P₀ a' * gfn (s a') by
          rw [sum_comm, mul_sum]
          refine sum_congr rfl fun a' _ => ?_
          rw [← sum_mul, ← hQ₀avg a']; field_simp [h2p.ne'],
        mul_pow] at hcs
      have hdiv : (∑ a', P₀ a' * gfn (s a')) ^ 2 ≤ (∑ u', (∑ a', Q₀ u' a' * gfn (s a')) ^ 2) / c2 := by rw [le_div_iff₀ h2p]; nlinarith
      rw [sq, sum_mul_sum] at hdiv
      exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)) hdiv
    have hHex5_step := le_trans hstep3 (le_trans hstep2 hHex5_step_aux)
    have h1 : ∑ a', ∑ b', P₀ a' * P₀ b' * ((40501 / 50000 : ℝ) * ((1 - s b') * h (s a') + (1 - s a') * h (s b'))) ≤
        (17 / 20 : ℝ) * (H (orDist J_ind) - H (orDist J_ind₀)) + (3 / 20 : ℝ) * (H (orDist J_ex5) - H (orDist J_ex5₀)) := by
      have hpt := sum_le_sum (s := (univ : Finset (Fin n → Bool))) fun a' _ =>
        sum_le_sum (s := (univ : Finset (Fin n → Bool))) fun b' _ =>
          mul_le_mul_of_nonneg_left (hineq2 (s a') (s b') (hs0 a') (hs1 a') (hs0 b') (hs1 b')) (mul_nonneg (hP₀0 a') (hP₀0 b'))
      have hsp : ∑ a', ∑ b', P₀ a' * P₀ b' * ((17 / 20 : ℝ) * h ((1 - s a') * (1 - s b')) + (3 / 20 : ℝ) * gfn (s a') * gfn (s b')) =
          (17 / 20 : ℝ) * (∑ a', ∑ b', P₀ a' * P₀ b' * h ((1 - s a') * (1 - s b'))) +
          (3 / 20 : ℝ) * (∑ a', ∑ b', P₀ a' * P₀ b' * (gfn (s a') * gfn (s b'))) := by
        simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => by ring
      linarith
    have hlhs_eval : ∑ a', ∑ b', P₀ a' * P₀ b' * ((40501 / 50000 : ℝ) * ((1 - s b') * h (s a') + (1 - s a') * h (s b'))) =
        (2 * (40501 / 50000 : ℝ) * (1 - ∑ b', P₀ b' * s b')) * (∑ a', P₀ a' * h (s a')) := by
      have h1 : ∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s b') * h (s a')) = (1 - ∑ b', P₀ b' * s b') * (∑ a', P₀ a' * h (s a')) := by
        rw [← show ∑ b', P₀ b' * (1 - s b') = 1 - ∑ b', P₀ b' * s b' by simp_rw [mul_sub, mul_one, sum_sub_distrib, hP₀1],
          sum_comm, sum_mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have h2 : ∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s a') * h (s b')) = (1 - ∑ b', P₀ b' * s b') * (∑ a', P₀ a' * h (s a')) := by
        rw [← h1, sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      calc ∑ a', ∑ b', P₀ a' * P₀ b' * ((40501 / 50000 : ℝ) * ((1 - s b') * h (s a') + (1 - s a') * h (s b')))
          = (40501 / 50000 : ℝ) * ((∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s b') * h (s a'))) +
            ∑ a', ∑ b', P₀ a' * P₀ b' * ((1 - s a') * h (s b'))) := by
            simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [h1, h2]; ring
    have hmarg0 : ∑ b', P₀ b' * s b' ≤ 38273 / 100000 := by
      have hm0 := hmarg 0; rw [← Equiv.sum_comp (consEquiv n)] at hm0
      simp only [consEquiv, Equiv.coe_fn_mk, Fintype.sum_prod_type_right, Fintype.sum_bool, Fin.cons_zero, ↓reduceIte, Bool.false_eq_true, add_zero, hP_true] at hm0
      exact hm0
    have hHP_diff : H P - H P₀ = ∑ a', P₀ a' * h (s a') := by
      have heq : ∑ a', P₀ a' * h (P (Fin.cons true a') / P₀ a') = ∑ a', P₀ a' * h (s a') :=
        sum_congr rfl fun a' _ => by by_cases h0 : P₀ a' = 0 <;> simp [s, h0]
      linarith [H_succ_eq P hP0]
    have hH_nn : 0 ≤ ∑ a', P₀ a' * h (s a') := sum_nonneg fun a' _ => mul_nonneg (hP₀0 a') (h_nonneg (hs0 a') (hs1 a'))
    have hrat : 2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ) ≤ 2 * (40501 / 50000 : ℝ) * (1 - ∑ b', P₀ b' * s b') := by nlinarith
    rw [hlhs_eval] at h1
    have hstep := le_trans (mul_le_mul_of_nonneg_right hrat hH_nn) h1
    change _ ≤ (17 / 20 : ℝ) * H (orDist J_ind) + (3 / 20 : ℝ) * H (orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ (n + 1) : ℕ) : ℝ))
    have hJex5 : orDist J_ex5 = orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ (n + 1) : ℕ) : ℝ) := by simp only [J_ex5, hc2]
    rw [← hJex5]; linarith [hIH, hstep, hHP_diff]

theorem main_from_cert (hcert : checkBox 32 200000 20000000000 200000 20000000000 = true) :
    (0.38272 : ℝ) < Constant6a.C6a := by
  let S : Set ℝ := {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
    (∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}}
  have hBdd : BddAbove S := ⟨1 / 2, fun c hc => by
    let A₀ : Finset (Finset ℕ) := {∅, {0}}
    have hne : A₀ ≠ {∅} := fun h => by
      have : ({0} : Finset ℕ) ∈ ({∅} : Finset (Finset ℕ)) := h ▸ by simp [A₀]
      simp at this
    have huc : ∀ X ∈ A₀, ∀ Y ∈ A₀, X ∪ Y ∈ A₀ := fun X hX Y hY => by
      simp only [A₀, mem_insert, mem_singleton] at hX hY ⊢; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl <;> simp
    obtain ⟨i, hi⟩ := hc A₀ hne huc
    have hcardA : #A₀ = 2 := by simp [A₀]
    have hsub : #{x ∈ A₀ | i ∈ x} ≤ 1 := le_trans (card_le_card (t := ({{0}} : Finset (Finset ℕ))) (fun x hx => by
      simp only [A₀, mem_filter, mem_insert, mem_singleton] at hx ⊢
      rcases hx.1 with rfl | rfl
      · simp at hx
      · simp_all)) (by simp)
    rw [hcardA] at hi; have : (#{x ∈ A₀ | i ∈ x} : ℝ) ≤ 1 := by exact_mod_cast hsub
    norm_num at hi; linarith⟩
  have hmem : (38273 / 100000 : ℝ) ∈ S := by
    intro A hne huc
    by_cases hA0 : A = ∅
    · subst hA0; exact ⟨0, by simp⟩
    have hAne := nonempty_iff_ne_empty.mpr hA0
    by_cases hA1 : #A = 1
    · obtain ⟨X, rfl⟩ := card_eq_one.mp hA1
      obtain ⟨i, hi⟩ := (nonempty_iff_ne_empty (s := X)).mpr (fun h => hne (by rw [h]))
      refine ⟨i, ?_⟩
      have : {x ∈ ({X} : Finset (Finset ℕ)) | i ∈ x} = {X} := by
        ext x; simp only [mem_filter, mem_singleton]; exact ⟨And.left, fun h => ⟨h, h ▸ hi⟩⟩
      rw [this]; norm_num
    have hA2 : 2 ≤ #A := by have := hAne.card_pos; omega
    by_contra hcon; push Not at hcon
    let U : Finset ℕ := A.biUnion id; let n : ℕ := #U; let e : Fin n ≃ U := (equivFin U).symm
    let enc : Finset ℕ → (Fin n → Bool) := fun X k => decide ((e k).1 ∈ X)
    have henc_inj : Set.InjOn enc A := fun X hX Y hY heq => by
      ext m; by_cases hmU : m ∈ U
      · have h1 := congrFun heq (e.symm ⟨m, hmU⟩)
        simpa [enc] using h1
      · exact iff_of_false (fun hm => hmU (mem_biUnion.mpr ⟨X, hX, hm⟩)) (fun hm => hmU (mem_biUnion.mpr ⟨Y, hY, hm⟩))
    let B : Finset (Fin n → Bool) := A.image enc
    have hcardB : #B = #A := card_image_of_injOn henc_inj
    have hBne : B.Nonempty := image_nonempty.mpr hAne
    have hB_or : ∀ a ∈ B, ∀ b ∈ B, orVec a b ∈ B := fun a ha b hb => by
      obtain ⟨X, hX, rfl⟩ := mem_image.mp ha; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hb
      exact mem_image.mpr ⟨X ∪ Y, huc X hX Y hY, funext fun k => by simp [enc, orVec, mem_union]⟩
    let P : (Fin n → Bool) → ℝ := fun x => if x ∈ B then (1 : ℝ) / (#B : ℝ) else 0
    have hBpos : (0 : ℝ) < (#B : ℝ) := Nat.cast_pos.mpr hBne.card_pos
    have hP0 : ∀ x, 0 ≤ P x := fun x => by simp only [P]; split_ifs; exact div_nonneg zero_le_one hBpos.le; exact le_rfl
    have hP1 : ∑ x, P x = 1 := by
      simp only [P]; rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]; field_simp [hBpos.ne']
    have hmarg : ∀ k : Fin n, ∑ x, (if x k = true then P x else 0) ≤ 38273 / 100000 := fun k => by
      have hk := (hcon (e k).1).le
      have hcnt : #{x ∈ B | x k = true} = #{X ∈ A | (e k).1 ∈ X} := by
        rw [show {x ∈ B | x k = true} = ({X ∈ A | (e k).1 ∈ X}).image enc by
          ext x; simp only [B, mem_filter, mem_image]
          exact ⟨fun ⟨⟨X, hX, he⟩, hx⟩ => ⟨X, ⟨hX, by rw [← he] at hx; simpa [enc] using hx⟩, he⟩,
                 fun ⟨X, ⟨hX, hX'⟩, he⟩ => ⟨⟨X, hX, he⟩, by rw [← he]; simpa [enc] using hX'⟩⟩]
        exact card_image_of_injOn (henc_inj.mono (filter_subset _ _))
      have hsum_k : ∑ x : Fin n → Bool, (if x k = true then P x else 0) = (#{x ∈ B | x k = true} : ℝ) / (#B : ℝ) := by
        simp_rw [show ∀ x : Fin n → Bool, (if x k = true then P x else 0) = if x ∈ {y ∈ B | y k = true} then (1 : ℝ) / (#B : ℝ) else 0
          from fun x => by simp only [P, mem_filter]; split_ifs <;> simp_all]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, mul_one_div]
      rw [hsum_k, hcnt, hcardB, div_le_iff₀ (by rw [← hcardB]; exact hBpos)]; linarith
    obtain ⟨Q, hQ0, hQ1, hQsupp, _, hmain⟩ := master_coupling_induction (Ineq2ST_of_box hcert) n P hP0 hP1 hmarg
    let P_ind := orDist fun a b => P a * P b
    let R_ex5 := orDist fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)
    have hPind0 := orDist_nonneg (fun a b => mul_nonneg (hP0 a) (hP0 b))
    have hPind1 := orDist_sum (J := fun a b => P a * P b) (by simp_rw [← mul_sum, hP1, mul_one, hP1])
    have hPind_supp := orDist_supp hB_or (J := fun a b => P a * P b) fun a b hab => by
      rcases hab with ha | hb <;> simp [P, *]
    have hRex50 := orDist_nonneg (J := fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ))
      (fun _ _ => div_nonneg (sum_nonneg fun u _ => mul_nonneg (hQ0 u _) (hQ0 u _)) (by positivity))
    have hRex51 := orDist_sum (J := fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)) (by
      simp_rw [← sum_div]
      have h1 : ∀ u, ∑ a, ∑ b, Q u a * Q u b = 1 := fun u => by simp_rw [← mul_sum, hQ1 u, mul_one, hQ1 u]
      have h2p : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      rw [show ∑ a, ∑ b, ∑ u, Q u a * Q u b = ∑ u, ∑ a, ∑ b, Q u a * Q u b from
        (sum_congr rfl fun _ _ => sum_comm).trans sum_comm]
      simp_rw [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, show (Fintype.card (Fin n → Bool) : ℝ) = ((2 ^ n : ℕ) : ℝ) by simp,
        div_self h2p.ne'])
    have hRex5_supp := orDist_supp hB_or (J := fun a b => (∑ u, Q u a * Q u b) / ((2 ^ n : ℕ) : ℝ)) fun a b hab => by
      have : ∀ u, Q u a * Q u b = 0 := fun u => by
        rcases hab with ha | hb
        · simp [hQsupp u a (by simp [P, ha])]
        · simp [hQsupp u b (by simp [P, hb])]
      simp [this]
    have hHP_eq : H P = log (#B : ℝ) := H_unif B hBne
    have hHP_pos : 0 < H P := by rw [hHP_eq]; apply log_pos; exact_mod_cast (by linarith [hcardB] : 1 < #B)
    have h1 := H_le_log_card B P_ind hPind0 hPind1 hPind_supp hBne
    have h2 := H_le_log_card B R_ex5 hRex50 hRex51 hRex5_supp hBne
    rw [← hHP_eq] at h1 h2
    have hratio : (1 : ℝ) < 2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ) := by norm_num
    change _ ≤ (17 / 20 : ℝ) * H P_ind + (3 / 20 : ℝ) * H R_ex5 at hmain
    have hlow : H P < (2 * (40501 / 50000 : ℝ) * (1 - 38273 / 100000 : ℝ)) * H P := by
      simpa using mul_lt_mul_of_pos_right hratio hHP_pos
    linarith only [hmain, h1, h2, hlow]
  exact lt_of_lt_of_le (by norm_num : (0.38272 : ℝ) < 38273 / 100000) (le_csSup hBdd hmem)

end C6aProof

theorem OMA.solution : type_of% @Constant6a.c6a_lower_bound_improved :=
  C6aProof.main_from_cert C6aProof.cert_ok

