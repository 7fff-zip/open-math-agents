import OMAStatements.S_arxiv_2004_06232

open scoped Topology
open MeasureTheory Filter Set Real

namespace OMA.Arxiv200406232Proof

/-! ### Part 1: Basic definitions, zeta(3), Li2, Li3, continuity, duplication, derivatives -/

noncomputable def Z2 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

noncomputable def Z3 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

noncomputable def Li2 (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 2

noncomputable def Li3 (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n : ℝ) + 1) ^ 3

private lemma summable_one_div_add_one_sq :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using hshift

private lemma summable_one_div_add_one_cube :
    Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3) := by
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) 1).mpr h
  simpa [Nat.cast_add, Nat.cast_one] using hshift

private lemma riemannZeta_three_re : (riemannZeta 3).re = Z3 := by
  have h : riemannZeta (3 : ℕ) = ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ 3 :=
    zeta_nat_eq_tsum_of_gt_one (by norm_num)
  have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
  rw [h3, h]
  have hs_real : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hcast : (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ 3) =
      fun n : ℕ => (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    ext n; simp
  rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [Z3, hs_real.tsum_eq_zero_add]
  simp [Nat.cast_add, Nat.cast_one]

private lemma summable_Li2_term {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm_bounded summable_one_div_add_one_sq (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos]
  gcongr
  exact pow_le_one₀ (abs_nonneg x) hx

private lemma summable_Li3_term {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 3) := by
  refine Summable.of_norm_bounded summable_one_div_add_one_cube (fun n => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos]
  gcongr
  exact pow_le_one₀ (abs_nonneg x) hx

private lemma continuousOn_Li2 : ContinuousOn Li2 (Icc (-1) 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2)
    (fun n => (continuous_pow (n + 1)).div_const _ |>.continuousOn)
    summable_one_div_add_one_sq (fun n x hx => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos]
  have habs : |x| ≤ 1 := abs_le.mpr hx
  gcongr
  exact pow_le_one₀ (abs_nonneg x) habs

private lemma continuousOn_Li3 : ContinuousOn Li3 (Icc (-1) 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 3)
    (fun n => (continuous_pow (n + 1)).div_const _ |>.continuousOn)
    summable_one_div_add_one_cube (fun n x hx => ?_)
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos hpos]
  have habs : |x| ≤ 1 := abs_le.mpr hx
  gcongr
  exact pow_le_one₀ (abs_nonneg x) habs

private lemma continuousAt_Li2 {x : ℝ} (hx : |x| < 1) : ContinuousAt Li2 x :=
  continuousOn_Li2.continuousAt (Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2)

private lemma continuousAt_Li3 {x : ℝ} (hx : |x| < 1) : ContinuousAt Li3 x :=
  continuousOn_Li3.continuousAt (Icc_mem_nhds (abs_lt.mp hx).1 (abs_lt.mp hx).2)

private lemma tendsto_one_sub_nhdsGT_zero :
    Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun t : ℝ => (1 : ℝ) - t) (𝓝 0) (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    show 1 - t < 1
    linarith [show (0 : ℝ) < t from ht]

private lemma Li2_zero : Li2 0 = 0 := by simp [Li2]
private lemma Li3_zero : Li3 0 = 0 := by simp [Li3]
private lemma Li2_one : Li2 1 = Z2 := by simp [Li2, Z2]
private lemma Li3_one : Li3 1 = Z3 := by simp [Li3, Z3]

private lemma Li2_duplication {x : ℝ} (hx : |x| ≤ 1) :
    Li2 x + Li2 (-x) = (1 / 2) * Li2 (x ^ 2) := by
  have hx' : |-x| ≤ 1 := by simpa using hx
  have hs1 := summable_Li2_term hx
  have hs2 := summable_Li2_term hx'
  rw [Li2, Li2, ← hs1.tsum_add hs2]
  set f : ℕ → ℝ := fun n => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 + (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 2
  have heven_eq : (fun k : ℕ => f (2 * k)) = fun _ => 0 := by
    ext k
    dsimp [f]
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul]]
    ring
  have hodd_eq : (fun k : ℕ => f (2 * k + 1)) =
      fun k : ℕ => (1 / 2 : ℝ) * ((x ^ 2) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) := by
    ext k
    dsimp [f]
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, neg_pow, pow_mul (-1 : ℝ), show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    rw [pow_mul]
    push_cast
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have heven : Summable (fun k : ℕ => f (2 * k)) := by rw [heven_eq]; exact summable_zero
  have hodd : Summable (fun k : ℕ => f (2 * k + 1)) := by
    rw [hodd_eq]; exact (summable_Li2_term hx2).mul_left (1 / 2 : ℝ)
  rw [← tsum_even_add_odd heven hodd, heven_eq, hodd_eq, tsum_zero, zero_add, tsum_mul_left, Li2]

private lemma Li3_duplication {x : ℝ} (hx : |x| ≤ 1) :
    Li3 x + Li3 (-x) = (1 / 4) * Li3 (x ^ 2) := by
  have hx' : |-x| ≤ 1 := by simpa using hx
  have hs1 := summable_Li3_term hx
  have hs2 := summable_Li3_term hx'
  rw [Li3, Li3, ← hs1.tsum_add hs2]
  set f : ℕ → ℝ := fun n => x ^ (n + 1) / ((n : ℝ) + 1) ^ 3 + (-x) ^ (n + 1) / ((n : ℝ) + 1) ^ 3
  have heven_eq : (fun k : ℕ => f (2 * k)) = fun _ => 0 := by
    ext k
    dsimp [f]
    rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul]]
    ring
  have hodd_eq : (fun k : ℕ => f (2 * k + 1)) =
      fun k : ℕ => (1 / 4 : ℝ) * ((x ^ 2) ^ (k + 1) / ((k : ℝ) + 1) ^ 3) := by
    ext k
    dsimp [f]
    have h2 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [h2, neg_pow, pow_mul (-1 : ℝ), show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul]
    rw [pow_mul]
    push_cast
    have hpos : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hpos]
    ring
  have hx2 : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) hx
  have heven : Summable (fun k : ℕ => f (2 * k)) := by rw [heven_eq]; exact summable_zero
  have hodd : Summable (fun k : ℕ => f (2 * k + 1)) := by
    rw [hodd_eq]; exact (summable_Li3_term hx2).mul_left (1 / 4 : ℝ)
  rw [← tsum_even_add_odd heven hodd, heven_eq, hodd_eq, tsum_zero, zero_add, tsum_mul_left, Li3]

private lemma Li2_neg_one : Li2 (-1) = -(1 / 2) * Z2 := by
  have h := Li2_duplication (x := 1) (by norm_num)
  rw [one_pow, Li2_one] at h
  linarith

private lemma Li3_neg_one : Li3 (-1) = -(3 / 4) * Z3 := by
  have h := Li3_duplication (x := 1) (by norm_num)
  rw [one_pow, Li3_one] at h
  linarith

private lemma tendsto_Li2_nhdsLT_one : Tendsto Li2 (𝓝[<] 1) (𝓝 Z2) := by
  have hc : ContinuousWithinAt Li2 (Icc (-1) 1) 1 := continuousOn_Li2 1 (by norm_num)
  rw [ContinuousWithinAt, Li2_one] at hc
  refine hc.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  exact ⟨ht.1.le, ht.2.le⟩

private lemma tendsto_Li3_nhdsLT_one : Tendsto Li3 (𝓝[<] 1) (𝓝 Z3) := by
  have hc : ContinuousWithinAt Li3 (Icc (-1) 1) 1 := continuousOn_Li3 1 (by norm_num)
  rw [ContinuousWithinAt, Li3_one] at hc
  refine hc.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  exact ⟨ht.1.le, ht.2.le⟩

private lemma tendsto_Li3_nhdsGT_neg_one : Tendsto Li3 (𝓝[>] (-1)) (𝓝 (-(3 / 4) * Z3)) := by
  have hc : ContinuousWithinAt Li3 (Icc (-1) 1) (-1) := continuousOn_Li3 (-1) (by norm_num)
  rw [ContinuousWithinAt, Li3_neg_one] at hc
  refine hc.mono_left (nhdsWithin_le_iff.mpr ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with t ht
  exact ⟨ht.1.le, ht.2.le⟩

private lemma hasDerivAt_Li2 {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt Li2 (-Real.log (1 - x) / x) x := by
  obtain ⟨r, hxr, hr1⟩ : ∃ r : ℝ, |x| < r ∧ r < 1 := exists_between hx
  have hr0 : 0 ≤ r := le_trans (abs_nonneg x) hxr.le
  have hsum_u : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hderiv : HasDerivAt (fun z : ℝ => ∑' n : ℕ, z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (∑' n : ℕ, x ^ n / ((n : ℝ) + 1)) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z => z ^ (n + 1) / ((n : ℝ) + 1) ^ 2)
      (g' := fun n z => z ^ n / ((n : ℝ) + 1))
      (u := fun n : ℕ => r ^ n)
      (t := Ioo (-r) r) (y₀ := 0) hsum_u isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ?_) (fun n y hy => ?_)
      ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
      (by simp) (abs_lt.mp hxr)
    · have hd := (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 2)
      have heq : (↑(n + 1) : ℝ) * y ^ (n + 1 - 1) / ((n : ℝ) + 1) ^ 2 = y ^ n / ((n : ℝ) + 1) := by
        have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp [hpos]
      rwa [heq] at hd
    · rw [Real.norm_eq_abs, abs_div, abs_pow]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [abs_of_pos hpos]
      have hyr : |y| ≤ r := (abs_lt.mpr hy).le
      calc |y| ^ n / ((n : ℝ) + 1) ≤ |y| ^ n / 1 := by
            gcongr; linarith
        _ = |y| ^ n := div_one _
        _ ≤ r ^ n := by gcongr
  have hlog : HasSum (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1)) (-Real.log (1 - x)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one hx
  have hdiv : HasSum (fun n : ℕ => x ^ n / ((n : ℝ) + 1)) (-Real.log (1 - x) / x) := by
    have h1 := hlog.div_const x
    have heq : (fun n : ℕ => x ^ (n + 1) / ((n : ℝ) + 1) / x) =
        fun n : ℕ => x ^ n / ((n : ℝ) + 1) := by
      ext n
      rw [pow_succ]
      field_simp [hx0]
    rwa [heq] at h1
  rw [hdiv.tsum_eq] at hderiv
  exact hderiv

private lemma hasDerivAt_Li3 {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasDerivAt Li3 (Li2 x / x) x := by
  have hderiv : HasDerivAt (fun z : ℝ => ∑' n : ℕ, z ^ (n + 1) / ((n : ℝ) + 1) ^ 3)
      (∑' n : ℕ, x ^ n / ((n : ℝ) + 1) ^ 2) x := by
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun n z => z ^ (n + 1) / ((n : ℝ) + 1) ^ 3)
      (g' := fun n z => z ^ n / ((n : ℝ) + 1) ^ 2)
      (u := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2)
      (t := Ioo (-1) 1) (y₀ := 0) summable_one_div_add_one_sq isOpen_Ioo isPreconnected_Ioo
      (fun n y _ => ?_) (fun n y hy => ?_)
      (by norm_num) (by simp)
      (abs_lt.mp hx)
    · have hd := (hasDerivAt_pow (n + 1) y).div_const (((n : ℝ) + 1) ^ 3)
      have heq : (↑(n + 1) : ℝ) * y ^ (n + 1 - 1) / ((n : ℝ) + 1) ^ 3 = y ^ n / ((n : ℝ) + 1) ^ 2 := by
        have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp [hpos]
      rwa [heq] at hd
    · rw [Real.norm_eq_abs, abs_div, abs_pow, abs_pow]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [abs_of_pos hpos]
      have hy1 : |y| ≤ 1 := (abs_lt.mpr hy).le
      gcongr
      exact pow_le_one₀ (abs_nonneg y) hy1
  have htsum : (∑' n : ℕ, x ^ n / ((n : ℝ) + 1) ^ 2) = Li2 x / x := by
    rw [Li2, ← tsum_div_const]
    congr 1; ext n
    field_simp [hx0]
    ring
  rw [htsum] at hderiv
  exact hderiv

/-- Mean-value constancy helper: continuous on [a, b] with zero derivative on (a, b) implies f a = f b. -/
private lemma eq_of_continuousOn_of_hasDerivAt_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f a = f b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rfl
  · obtain ⟨c, hcI, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hlt hc hd
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have : f b - f a = 0 := by
      have h0 : (f b - f a) / (b - a) = 0 := hslope.symm
      exact (div_eq_zero_iff.mp h0).resolve_right hne
    linarith

/-- Limit x * (log x)^n -> 0 as x -> 0+. -/
private lemma tendsto_mul_log_pow_nhdsGT_zero (n : ℕ) :
    Tendsto (fun x : ℝ => x * (Real.log x) ^ n) (𝓝[>] 0) (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 n one_ne_zero
  simp only [one_mul, add_zero] at h1
  have hcomp := h1.comp tendsto_inv_nhdsGT_zero
  have hneg : Tendsto (fun x : ℝ => (-1 : ℝ) ^ n * (Real.log x⁻¹ ^ n / x⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hcomp.const_mul ((-1 : ℝ) ^ n)
  refine hneg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  rw [Real.log_inv, neg_pow (Real.log x), div_inv_eq_mul]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * Real.log x ^ n * x)
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (x * Real.log x ^ n) := by ring
    _ = x * Real.log x ^ n := by rw [hsq, one_mul]

/-- Limit log(1 - x) * log x -> 0 as x -> 0+. -/
private lemma tendsto_log_one_sub_mul_log_nhdsGT_zero :
    Tendsto (fun x : ℝ => Real.log (1 - x) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have hder : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => (1 : ℝ) - x) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have h2 := h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa using h2
  have hslope : Tendsto (fun x : ℝ => Real.log (1 - x) / x) (𝓝[>] 0) (𝓝 (-1)) := by
    have hs := hder.tendsto_slope_zero
    have hs' := hs.mono_left (nhdsWithin_mono 0 (fun x (hx : 0 < x) => ne_of_gt hx))
    refine hs'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [Real.log_one, div_eq_inv_mul]
  have hmul := hslope.mul (tendsto_mul_log_pow_nhdsGT_zero 1)
  simp only [pow_one, mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp [hx0]

/-- Limit (log(1 - x))^2 * log x -> 0 as x -> 0+. -/
private lemma tendsto_log_one_sub_sq_mul_log_nhdsGT_zero :
    Tendsto (fun x : ℝ => (Real.log (1 - x)) ^ 2 * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log (1 - x)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => Real.log (1 - x)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    simpa [Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := h1.mul tendsto_log_one_sub_mul_log_nhdsGT_zero
  simp only [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards with x
  ring

/-! ### Part 2: Polylogarithm functional equations (Euler, Landen, Spence-Kummer) -/

private lemma hasDerivAt_Li2_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x)
    (habs : |g x| < 1) (hne : g x ≠ 0) :
    HasDerivAt (fun t => Li2 (g t)) (-Real.log (1 - g x) * (g' / g x)) x :=
  ((hasDerivAt_Li2 habs hne).comp x hg).congr_deriv (by ring)

private lemma hasDerivAt_Li3_comp {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x)
    (habs : |g x| < 1) (hne : g x ≠ 0) :
    HasDerivAt (fun t => Li3 (g t)) (Li2 (g x) * (g' / g x)) x :=
  ((hasDerivAt_Li3 habs hne).comp x hg).congr_deriv (by ring)

/-- Constancy on (a, b] given right-hand limit fa at a and zero derivative on (a, b). -/
private lemma eq_of_tendsto_nhdsGT_of_hasDerivAt_zero {f : ℝ → ℝ} {a b fa : ℝ} (hab : a < b)
    (hlim : Tendsto f (𝓝[>] a) (𝓝 fa))
    (hc : ContinuousOn f (Ioc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    f b = fa := by
  have heq : f =ᶠ[𝓝[>] a] fun _ => f b := by
    filter_upwards [Ioo_mem_nhdsGT hab] with x hx
    exact eq_of_continuousOn_of_hasDerivAt_zero hx.2.le
      (hc.mono (fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, ht.2⟩))
      (fun t ht => hd t ⟨lt_trans hx.1 ht.1, ht.2⟩)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) hlim

/-- Euler reflection identity for Li2 on (0, 1). -/
private lemma Li2_euler_reflection {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Li2 x + Li2 (1 - x) + Real.log x * Real.log (1 - x) = Z2 := by
  set f : ℝ → ℝ := fun t => Li2 t + Li2 (1 - t) + Real.log t * Real.log (1 - t)
  have hc : ContinuousOn f (Ioc 0 x) := by
    refine ((continuousOn_Li2.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hx.2]⟩)).add
      (continuousOn_Li2.comp (continuousOn_const.sub continuousOn_id)
        (fun t ht => by dsimp; exact ⟨by linarith [ht.2, hx.2], by linarith [ht.1]⟩))).add ?_
    refine (ContinuousOn.log continuousOn_id (fun t ht => ne_of_gt ht.1)).mul
      (ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        (fun t ht => by dsimp; linarith [ht.2, hx.2]))
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 Z2) := by
    have h1 : Tendsto Li2 (𝓝[>] 0) (𝓝 0) := by
      simpa [Li2_zero] using (continuousAt_Li2 (by norm_num : |(0 : ℝ)| < 1)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => Li2 (1 - t)) (𝓝[>] 0) (𝓝 Z2) :=
      tendsto_Li2_nhdsLT_one.comp tendsto_one_sub_nhdsGT_zero
    have h3 : Tendsto (fun t => Real.log t * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      simpa [mul_comm] using tendsto_log_one_sub_mul_log_nhdsGT_zero
    simpa [f] using (h1.add h2).add h3
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt f 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := lt_trans ht.2 hx.2
    have h1 : HasDerivAt Li2 (-Real.log (1 - t) / t) t :=
      hasDerivAt_Li2 (abs_lt.mpr ⟨by linarith, ht1⟩) (ne_of_gt ht0)
    have h2 : HasDerivAt (fun s => Li2 (1 - s)) (-Real.log (1 - (1 - t)) * (-1 / (1 - t))) t :=
      hasDerivAt_Li2_comp (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))
        (abs_lt.mpr ⟨by linarith, by linarith⟩) (by linarith)
    have h3 : HasDerivAt (fun s => Real.log s * Real.log (1 - s))
        (t⁻¹ * Real.log (1 - t) + Real.log t * ((-1) / (1 - t))) t := by
      have hl1 := Real.hasDerivAt_log (ne_of_gt ht0)
      have hl2 : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log (by linarith : 1 - t ≠ 0)
      exact hl1.mul hl2
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hne1 : t ≠ 0 := ne_of_gt ht0
    have hne2 : 1 - t ≠ 0 := by linarith
    have hsub : 1 - (1 - t) = t := by ring
    rw [hsub]
    field_simp [hne1, hne2]
    ring
  exact eq_of_tendsto_nhdsGT_of_hasDerivAt_zero (f := f) hx.1 hlim hc hd

private lemma Li2_half : Li2 (1 / 2) = (1 / 2) * Z2 - (1 / 2) * (Real.log 2) ^ 2 := by
  have h := Li2_euler_reflection (x := 1 / 2) (by norm_num)
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h12, hlog] at h
  linarith

/-- Landen identity for Li2 on (-1, 1/2]. -/
private lemma Li2_landen {x : ℝ} (hx1 : -1 < x) (hx2 : x ≤ 1 / 2) :
    Li2 x + Li2 (-x / (1 - x)) + (1 / 2) * (Real.log (1 - x)) ^ 2 = 0 := by
  set f : ℝ → ℝ := fun t => Li2 t + Li2 (-t / (1 - t)) + (1 / 2) * (Real.log (1 - t)) ^ 2
  have hf0 : f 0 = 0 := by simp [f, Li2_zero, Real.log_one]
  have hd_pt : ∀ t : ℝ, -1 < t → t < 1 / 2 → t ≠ 0 → HasDerivAt f 0 t := by
    intro t ht1 ht2 ht0
    have h1mt : 0 < 1 - t := by linarith
    have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt
    have hu_abs : |-t / (1 - t)| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos h1mt, div_lt_one h1mt]
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · rw [abs_of_neg hneg]; linarith
      · rw [abs_of_pos hpos]; linarith
    have hu_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0) h1mt_ne
    have h1 : HasDerivAt Li2 (-Real.log (1 - t) / t) t :=
      hasDerivAt_Li2 (abs_lt.mpr ⟨ht1, by linarith⟩) ht0
    have hu_deriv : HasDerivAt (fun s => -s / (1 - s)) (-1 / (1 - t) ^ 2) t := by
      have hn : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
      have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (hn.div hd h1mt_ne).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => Li2 (-s / (1 - s)))
        (-Real.log (1 - (-t / (1 - t))) * ((-1 / (1 - t) ^ 2) / (-t / (1 - t)))) t :=
      hasDerivAt_Li2_comp hu_deriv hu_abs hu_ne
    have h3 : HasDerivAt (fun s => (1 / 2 : ℝ) * (Real.log (1 - s)) ^ 2)
        ((1 / 2 : ℝ) * (2 * Real.log (1 - t) * ((-1) / (1 - t)))) t := by
      have hl : HasDerivAt (fun s => Real.log (1 - s)) ((-1) / (1 - t)) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1mt_ne
      exact ((hl.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have h1mu : 1 - (-t / (1 - t)) = (1 - t)⁻¹ := by field_simp [h1mt_ne]; ring
    rw [h1mu, Real.log_inv]
    field_simp [ht0, h1mt_ne]
    ring
  have hc_on : ∀ a b : ℝ, -1 < a → b ≤ 1 / 2 → ContinuousOn f (Icc a b) := by
    intro a b ha hb
    have hu_cont : ContinuousOn (fun t : ℝ => -t / (1 - t)) (Icc a b) :=
      continuousOn_id.neg.div (continuousOn_const.sub continuousOn_id)
        (fun t ht => by dsimp; linarith [ht.2, hb])
    have hu_maps : MapsTo (fun t : ℝ => -t / (1 - t)) (Icc a b) (Icc (-1) 1) := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2, hb]
      constructor
      · rw [le_div_iff₀ h1mt]; linarith [ht.2, hb]
      · rw [div_le_iff₀ h1mt]; linarith [ht.1, ha]
    refine ((continuousOn_Li2.mono (fun t ht => ⟨by linarith [ht.1, ha], by linarith [ht.2, hb]⟩)).add
      (continuousOn_Li2.comp hu_cont hu_maps)).add ?_
    refine continuousOn_const.mul ((ContinuousOn.log (continuousOn_const.sub continuousOn_id)
      (fun t ht => by dsimp; linarith [ht.2, hb])).pow 2)
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have h := eq_of_continuousOn_of_hasDerivAt_zero hneg.le (hc_on x 0 hx1 (by norm_num))
      (fun t ht => hd_pt t (lt_trans hx1 ht.1) (by linarith [ht.2]) (ne_of_lt ht.2))
    dsimp [f] at h hf0; linarith
  · exact hf0
  · have h := eq_of_continuousOn_of_hasDerivAt_zero hpos.le (hc_on 0 x (by norm_num) hx2)
      (fun t ht => hd_pt t (by linarith [ht.1]) (lt_of_lt_of_le ht.2 hx2) (ne_of_gt ht.1))
    dsimp [f] at h hf0; linarith

/-- Landen identity for Li3 on (0, 1/2]. -/
private lemma Li3_landen {x : ℝ} (hx1 : 0 < x) (hx2 : x ≤ 1 / 2) :
    Li3 x + Li3 (1 - x) + Li3 (-x / (1 - x))
      - (1 / 6) * (Real.log (1 - x)) ^ 3
      + (1 / 2) * Real.log x * (Real.log (1 - x)) ^ 2
      - Z2 * Real.log (1 - x) = Z3 := by
  set f : ℝ → ℝ := fun t =>
    Li3 t + Li3 (1 - t) + Li3 (-t / (1 - t))
      - (1 / 6) * (Real.log (1 - t)) ^ 3
      + (1 / 2) * Real.log t * (Real.log (1 - t)) ^ 2
      - Z2 * Real.log (1 - t)
  have hc : ContinuousOn f (Ioc 0 x) := by
    have hu_cont : ContinuousOn (fun t : ℝ => -t / (1 - t)) (Ioc 0 x) :=
      continuousOn_id.neg.div (continuousOn_const.sub continuousOn_id)
        (fun t ht => by dsimp; linarith [ht.2, hx2])
    have hu_maps : MapsTo (fun t : ℝ => -t / (1 - t)) (Ioc 0 x) (Icc (-1) 1) := by
      intro t ht
      have h1mt : 0 < 1 - t := by linarith [ht.2, hx2]
      exact ⟨by rw [le_div_iff₀ h1mt]; linarith [ht.2, hx2],
             by rw [div_le_iff₀ h1mt]; linarith [ht.1]⟩
    have hlog1 : ContinuousOn (fun t => Real.log (1 - t)) (Ioc 0 x) :=
      ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        (fun t ht => by dsimp; linarith [ht.2, hx2])
    have hlog0 : ContinuousOn (fun t => Real.log t) (Ioc 0 x) :=
      ContinuousOn.log continuousOn_id (fun t ht => ne_of_gt ht.1)
    exact (((((continuousOn_Li3.mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hx2]⟩)).add
      (continuousOn_Li3.comp (continuousOn_const.sub continuousOn_id)
        (fun t ht => by dsimp; exact ⟨by linarith [ht.2, hx2], by linarith [ht.1]⟩))).add
      (continuousOn_Li3.comp hu_cont hu_maps)).sub
      (continuousOn_const.mul (hlog1.pow 3))).add
      ((continuousOn_const.mul hlog0).mul (hlog1.pow 2))).sub
      (continuousOn_const.mul hlog1)
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 Z3) := by
    have h1 : Tendsto Li3 (𝓝[>] 0) (𝓝 0) := by
      simpa [Li3_zero] using (continuousAt_Li3 (by norm_num : |(0 : ℝ)| < 1)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t => Li3 (1 - t)) (𝓝[>] 0) (𝓝 Z3) :=
      tendsto_Li3_nhdsLT_one.comp tendsto_one_sub_nhdsGT_zero
    have hu0 : Tendsto (fun t : ℝ => -t / (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun t : ℝ => -t / (1 - t)) 0 :=
        continuousAt_id.neg.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun t => Li3 (-t / (1 - t))) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := (continuousAt_Li3 (by norm_num : |(0 : ℝ)| < 1)).tendsto
      rw [Li3_zero] at hc0
      exact hc0.comp hu0
    have hlog1 : Tendsto (fun t : ℝ => Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      have hc0 : ContinuousAt (fun t : ℝ => Real.log (1 - t)) 0 :=
        (continuousAt_const.sub continuousAt_id).log (by norm_num)
      simpa [Real.log_one] using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun t => (1 / 6 : ℝ) * (Real.log (1 - t)) ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hlog1.pow 3).const_mul (1 / 6 : ℝ)
    have h5 : Tendsto (fun t => (1 / 2 : ℝ) * Real.log t * (Real.log (1 - t)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h5' := tendsto_log_one_sub_sq_mul_log_nhdsGT_zero.const_mul (1 / 2 : ℝ)
      simp only [mul_zero] at h5'
      refine h5'.congr' ?_
      filter_upwards with t
      ring
    have h6 : Tendsto (fun t => Z2 * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlog1.const_mul Z2
    simpa [f] using ((((h1.add h2).add h3).sub h4).add h5).sub h6
  have hd : ∀ t ∈ Ioo 0 x, HasDerivAt f 0 t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht12 : t < 1 / 2 := lt_of_lt_of_le ht.2 hx2
    have h1mt : 0 < 1 - t := by linarith
    have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hu_abs : |-t / (1 - t)| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos ht0, abs_of_pos h1mt, div_lt_one h1mt]; linarith
    have hu_ne : -t / (1 - t) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht_ne) h1mt_ne
    have h1 : HasDerivAt Li3 (Li2 t / t) t :=
      hasDerivAt_Li3 (abs_lt.mpr ⟨by linarith, by linarith⟩) ht_ne
    have h2 : HasDerivAt (fun s => Li3 (1 - s)) (Li2 (1 - t) * (-1 / (1 - t))) t :=
      hasDerivAt_Li3_comp (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))
        (abs_lt.mpr ⟨by linarith, by linarith⟩) h1mt_ne
    have hu_deriv : HasDerivAt (fun s => -s / (1 - s)) (-1 / (1 - t) ^ 2) t := by
      have hn : HasDerivAt (fun s => -s) (-1) t := (hasDerivAt_id t).neg
      have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (hn.div hd h1mt_ne).congr_deriv (by ring)
    have h3 : HasDerivAt (fun s => Li3 (-s / (1 - s)))
        (Li2 (-t / (1 - t)) * ((-1 / (1 - t) ^ 2) / (-t / (1 - t)))) t :=
      hasDerivAt_Li3_comp hu_deriv hu_abs hu_ne
    have hl1 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1mt_ne
    have hl0 : HasDerivAt (fun s => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
    have h4 : HasDerivAt (fun s => (1 / 6 : ℝ) * (Real.log (1 - s)) ^ 3)
        ((1 / 6 : ℝ) * (3 * (Real.log (1 - t)) ^ 2 * (-1 / (1 - t)))) t :=
      ((hl1.pow 3).const_mul (1 / 6 : ℝ)).congr_deriv (by ring)
    have h5 : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log s * (Real.log (1 - s)) ^ 2)
        (((1 / 2 : ℝ) * t⁻¹) * (Real.log (1 - t)) ^ 2
          + ((1 / 2 : ℝ) * Real.log t) * (2 * Real.log (1 - t) * (-1 / (1 - t)))) t :=
      ((hl0.const_mul (1 / 2 : ℝ)).mul (hl1.pow 2)).congr_deriv
        (by dsimp only [Pi.pow_apply]; ring)
    have h6 : HasDerivAt (fun s => Z2 * Real.log (1 - s)) (Z2 * (-1 / (1 - t))) t :=
      hl1.const_mul Z2
    refine (((((h1.add h2).add h3).sub h4).add h5).sub h6).congr_deriv ?_
    have hEuler := Li2_euler_reflection (x := t) ⟨ht0, by linarith⟩
    have hLanden := Li2_landen (x := t) (by linarith) ht12.le
    have hLi2_1mt : Li2 (1 - t) = Z2 - Li2 t - Real.log t * Real.log (1 - t) := by linarith
    have hLi2_u : Li2 (-t / (1 - t)) = -Li2 t - (1 / 2) * (Real.log (1 - t)) ^ 2 := by linarith
    rw [hLi2_1mt, hLi2_u]
    field_simp [ht_ne, h1mt_ne]
    ring
  exact eq_of_tendsto_nhdsGT_of_hasDerivAt_zero (f := f) hx1 hlim hc hd

private lemma Li3_half :
    Li3 (1 / 2) = (7 / 8) * Z3 - (1 / 2) * Z2 * Real.log 2 + (1 / 6) * (Real.log 2) ^ 3 := by
  have h := Li3_landen (x := 1 / 2) (by norm_num) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h2 : -(1 / 2 : ℝ) / (1 - 1 / 2) = -1 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [h2, h1, hlog, Li3_neg_one] at h
  linarith

/-! #### Spence-Kummer 1-variable specialization at x = 1/2 on [1/2, 2/3] -/

private noncomputable def skA (y : ℝ) : ℝ :=
  -Li2 (2 * (1 - y) ^ 2 / y) + Li2 (y / 2) - Li2 (1 / (2 * y))
    + 2 * Li2 ((1 - y) / y) - 2 * Li2 (-y / (2 * (1 - y))) - 2 * Li2 y
    - (Real.log (2 * (1 - y))) ^ 2

private noncomputable def skB (y : ℝ) : ℝ :=
  -2 * Li2 (2 * (1 - y) ^ 2 / y) + 2 * Li2 (2 * (1 - y)) + 2 * Li2 ((1 - y) / y)
    + 2 * Li2 (-(1 - y)) - 2 * Li2 (-y / (2 * (1 - y)))
    - (2 * Z2 - 2 * Real.log y * Real.log (2 * (1 - y)) + (Real.log (2 * (1 - y))) ^ 2)

private noncomputable def skS (y : ℝ) : ℝ :=
  Li3 (2 * (1 - y) ^ 2 / y) + Li3 (y / 2) + Li3 (1 / (2 * y))
    - 2 * Li3 (2 * (1 - y)) - 2 * Li3 ((1 - y) / y)
    - 2 * Li3 (-(1 - y)) - 2 * Li3 (-y / (2 * (1 - y)))
    - 2 * Li3 (1 / 2) - 2 * Li3 y

private noncomputable def skR (y : ℝ) : ℝ :=
  -2 * Z3 - 2 * Z2 * Real.log (2 * (1 - y))
    + Real.log y * (Real.log (2 * (1 - y))) ^ 2
    - (1 / 3) * (Real.log (2 * (1 - y))) ^ 3

private lemma sk_arg_bounds {y : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) (2 / 3)) :
    0 < y ∧ 0 < 1 - y ∧ 0 < 2 * y - 1 ∧ 0 < 2 - y ∧
    |2 * (1 - y) ^ 2 / y| < 1 ∧ |y / 2| < 1 ∧ |1 / (2 * y)| < 1 ∧
    |2 * (1 - y)| < 1 ∧ |(1 - y) / y| < 1 ∧ |-(1 - y)| < 1 ∧
    |-y / (2 * (1 - y))| < 1 ∧ |y| < 1 := by
  have hy1 : 1 / 2 < y := hy.1
  have hy2 : y < 2 / 3 := hy.2
  have h1 : 0 < y := by linarith
  have h2 : 0 < 1 - y := by linarith
  have h3 : 0 < 2 * y - 1 := by linarith
  have h4 : 0 < 2 - y := by linarith
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos (by positivity), div_lt_one h1]
    nlinarith
  · rw [abs_of_pos (by positivity)]; linarith
  · rw [abs_of_pos (by positivity), div_lt_one (by positivity)]; linarith
  · rw [abs_of_pos (by positivity)]; linarith
  · rw [abs_of_pos (by positivity), div_lt_one h1]; linarith
  · rw [abs_neg, abs_of_pos h2]; linarith
  · rw [abs_div, abs_neg, abs_of_pos h1, abs_of_pos (by positivity : 0 < 2 * (1 - y)),
        div_lt_one (by positivity)]; linarith
  · rw [abs_of_pos h1]; linarith

private lemma sk_arg_Icc {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (2 / 3)) :
    2 * (1 - y) ^ 2 / y ∈ Icc (-1 : ℝ) 1 ∧
    y / 2 ∈ Icc (-1 : ℝ) 1 ∧
    1 / (2 * y) ∈ Icc (-1 : ℝ) 1 ∧
    2 * (1 - y) ∈ Icc (-1 : ℝ) 1 ∧
    (1 - y) / y ∈ Icc (-1 : ℝ) 1 ∧
    -(1 - y) ∈ Icc (-1 : ℝ) 1 ∧
    -y / (2 * (1 - y)) ∈ Icc (-1 : ℝ) 1 ∧
    y ∈ Icc (-1 : ℝ) 1 := by
  have hy1 : 1 / 2 ≤ y := hy.1
  have hy2 : y ≤ 2 / 3 := hy.2
  have h1 : 0 < y := by linarith
  have h2 : 0 < 1 - y := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by linarith [show (0 : ℝ) ≤ 2 * (1 - y) ^ 2 / y by positivity],
           (div_le_one h1).mpr (by nlinarith)⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [show (0 : ℝ) ≤ 1 / (2 * y) by positivity],
           (div_le_one (by positivity)).mpr (by linarith)⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith [show (0 : ℝ) ≤ (1 - y) / y by positivity],
           (div_le_one h1).mpr (by linarith)⟩
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨(le_div_iff₀ (by positivity : 0 < 2 * (1 - y))).mpr (by linarith),
           (div_le_iff₀ (by positivity : 0 < 2 * (1 - y))).mpr (by linarith)⟩
  · exact ⟨by linarith, by linarith⟩

private lemma hasDerivAt_sk_args {y : ℝ} (hy : y ∈ Ioo (1 / 2 : ℝ) (2 / 3)) :
    HasDerivAt (fun t : ℝ => 2 * (1 - t) ^ 2 / t)
      (2 * (1 - y) ^ 2 / y * (-2 / (1 - y) - 1 / y)) y ∧
    HasDerivAt (fun t : ℝ => t / 2) (y / 2 * (1 / y)) y ∧
    HasDerivAt (fun t : ℝ => 1 / (2 * t)) (1 / (2 * y) * (-1 / y)) y ∧
    HasDerivAt (fun t : ℝ => 2 * (1 - t)) (2 * (1 - y) * (-1 / (1 - y))) y ∧
    HasDerivAt (fun t : ℝ => (1 - t) / t) ((1 - y) / y * (-1 / (1 - y) - 1 / y)) y ∧
    HasDerivAt (fun t : ℝ => -(1 - t)) (-(1 - y) * (-1 / (1 - y))) y ∧
    HasDerivAt (fun t : ℝ => -t / (2 * (1 - t)))
      (-y / (2 * (1 - y)) * (1 / y + 1 / (1 - y))) y := by
  have hy0 : y ≠ 0 := by linarith [hy.1]
  have h1y : 1 - y ≠ 0 := by linarith [hy.2]
  have hd1y : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnum : HasDerivAt (fun t : ℝ => 2 * (1 - t) ^ 2) (2 * (2 * (1 - y) * (-1))) y :=
      ((hd1y.pow 2).const_mul (2 : ℝ)).congr_deriv (by ring)
    exact (hnum.div (hasDerivAt_id y) hy0).congr_deriv
      (by simp only [id_eq]; field_simp [hy0, h1y])
  · exact ((hasDerivAt_id y).div_const (2 : ℝ)).congr_deriv (by field_simp [hy0])
  · have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
      simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
    exact ((hasDerivAt_const y (1 : ℝ)).div hden (by positivity : 2 * y ≠ 0)).congr_deriv
      (by field_simp [hy0]; ring)
  · exact (hd1y.const_mul (2 : ℝ)).congr_deriv (by field_simp [h1y])
  · exact (hd1y.div (hasDerivAt_id y) hy0).congr_deriv
      (by simp only [id_eq]; field_simp [hy0, h1y])
  · exact hd1y.neg.congr_deriv (by field_simp [h1y])
  · have hden : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) y := by
      simpa using hd1y.const_mul (2 : ℝ)
    exact ((hasDerivAt_id y).neg.div hden (by positivity : 2 * (1 - y) ≠ 0)).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; field_simp [hy0, h1y]; ring)

private lemma skA_eq_zero {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (2 / 3)) : skA y = 0 := by
  have h0 : skA (1 / 2) = 0 := by
    dsimp [skA]
    have hdup := Li2_duplication (x := 1 / 2) (by norm_num)
    norm_num [Real.log_one] at hdup ⊢
    linarith
  have hc : ContinuousOn skA (Icc (1 / 2) (2 / 3)) := by
    have hm := fun t (ht : t ∈ Icc (1 / 2 : ℝ) (2 / 3)) => sk_arg_Icc ht
    have h1 : ContinuousOn (fun t : ℝ => Li2 (2 * (1 - t) ^ 2 / t)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).div
          continuousOn_id (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).1)
    have h2 : ContinuousOn (fun t : ℝ => Li2 (t / 2)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp (continuousOn_id.div_const 2)
        (fun t ht => (hm t ht).2.1)
    have h3 : ContinuousOn (fun t : ℝ => Li2 (1 / (2 * t))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).2.2.1)
    have h5 : ContinuousOn (fun t : ℝ => Li2 ((1 - t) / t)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        ((continuousOn_const.sub continuousOn_id).div continuousOn_id
          (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).2.2.2.2.1)
    have h7 : ContinuousOn (fun t : ℝ => Li2 (-t / (2 * (1 - t)))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        (continuousOn_id.neg.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun t ht => by dsimp; linarith [ht.2]))
        (fun t ht => (hm t ht).2.2.2.2.2.2.1)
    have h9 : ContinuousOn (fun t : ℝ => Li2 t) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.mono (fun t ht => (hm t ht).2.2.2.2.2.2.2)
    have hlog : ContinuousOn (fun t : ℝ => (Real.log (2 * (1 - t))) ^ 2) (Icc (1 / 2) (2 / 3)) :=
      (ContinuousOn.log (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => by dsimp; linarith [ht.2])).pow 2
    exact (((((h1.neg.add h2).sub h3).add (continuousOn_const.mul h5)).sub
      (continuousOn_const.mul h7)).sub (continuousOn_const.mul h9)).sub hlog
  have hd : ∀ t ∈ Ioo (1 / 2 : ℝ) (2 / 3), HasDerivAt skA 0 t := by
    intro t ht
    obtain ⟨ht0, h1t, h2t1, h2mt, hb1, hb2, hb3, _, hb5, _, hb7, hb9⟩ := sk_arg_bounds ht
    obtain ⟨ha1, ha2, ha3, _, ha5, _, ha7⟩ := hasDerivAt_sk_args ht
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
    have h2t1_ne : 2 * t - 1 ≠ 0 := ne_of_gt h2t1
    have h2mt_ne : 2 - t ≠ 0 := ne_of_gt h2mt
    have hd1 := (hasDerivAt_Li2_comp ha1 hb1 (by positivity)).neg
    have hd2 := hasDerivAt_Li2_comp ha2 hb2 (by positivity)
    have hd3 := hasDerivAt_Li2_comp ha3 hb3 (by positivity)
    have hd5 := (hasDerivAt_Li2_comp ha5 hb5 (by positivity)).const_mul (2 : ℝ)
    have hd7 := (hasDerivAt_Li2_comp ha7 hb7
      (div_ne_zero (neg_ne_zero.mpr ht_ne) (by positivity))).const_mul (2 : ℝ)
    have hd9 := (hasDerivAt_Li2 hb9 ht_ne).const_mul (2 : ℝ)
    have hdv : HasDerivAt (fun s : ℝ => Real.log (2 * (1 - s))) (-1 / (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (2 : ℝ)
      exact (hlin.log (by positivity : 2 * (1 - t) ≠ 0)).congr_deriv (by field_simp [h1t_ne])
    have hdlog : HasDerivAt (fun s : ℝ => (Real.log (2 * (1 - s))) ^ 2)
        (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t))) t :=
      (hdv.pow 2).congr_deriv (by ring)
    refine ((((((hd1.add hd2).sub hd3).add hd5).sub hd7).sub hd9).sub hdlog).congr_deriv ?_
    have e1 : 1 - 2 * (1 - t) ^ 2 / t = (2 * t - 1) * (2 - t) / t := by field_simp [ht_ne]; ring
    have e2 : 1 - t / 2 = (2 - t) / 2 := by ring
    have e3 : 1 - 1 / (2 * t) = (2 * t - 1) / (2 * t) := by field_simp [ht_ne]
    have e5 : 1 - (1 - t) / t = (2 * t - 1) / t := by field_simp [ht_ne]; ring
    have e7 : 1 - -t / (2 * (1 - t)) = (2 - t) / (2 * (1 - t)) := by field_simp [h1t_ne]; ring
    rw [e1, e2, e3, e5, e7]
    rw [Real.log_div (by positivity) ht_ne, Real.log_mul h2t1_ne h2mt_ne,
        Real.log_div h2mt_ne (by norm_num : (2 : ℝ) ≠ 0),
        Real.log_div h2t1_ne (by positivity : 2 * t ≠ 0), Real.log_mul (by norm_num) ht_ne,
        Real.log_div h2t1_ne ht_ne,
        Real.log_div h2mt_ne (by positivity : 2 * (1 - t) ≠ 0),
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1t_ne]
    field_simp [ht_ne, h1t_ne]
    ring
  have h := eq_of_continuousOn_of_hasDerivAt_zero hy.1
    (hc.mono (fun t ht => ⟨ht.1, le_trans ht.2 hy.2⟩))
    (fun t ht => hd t ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
  linarith [h0]

private lemma skB_eq_zero {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (2 / 3)) : skB y = 0 := by
  have h0 : skB (1 / 2) = 0 := by
    dsimp [skB]
    norm_num [Li2_one, Real.log_one]
  have hc : ContinuousOn skB (Icc (1 / 2) (2 / 3)) := by
    have hm := fun t (ht : t ∈ Icc (1 / 2 : ℝ) (2 / 3)) => sk_arg_Icc ht
    have h1 : ContinuousOn (fun t : ℝ => Li2 (2 * (1 - t) ^ 2 / t)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).div
          continuousOn_id (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).1)
    have h4 : ContinuousOn (fun t : ℝ => Li2 (2 * (1 - t))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => (hm t ht).2.2.2.1)
    have h5 : ContinuousOn (fun t : ℝ => Li2 ((1 - t) / t)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        ((continuousOn_const.sub continuousOn_id).div continuousOn_id
          (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).2.2.2.2.1)
    have h6 : ContinuousOn (fun t : ℝ => Li2 (-(1 - t))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp (continuousOn_const.sub continuousOn_id).neg
        (fun t ht => (hm t ht).2.2.2.2.2.1)
    have h7 : ContinuousOn (fun t : ℝ => Li2 (-t / (2 * (1 - t)))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li2.comp
        (continuousOn_id.neg.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun t ht => by dsimp; linarith [ht.2]))
        (fun t ht => (hm t ht).2.2.2.2.2.2.1)
    have hlv : ContinuousOn (fun t : ℝ => Real.log (2 * (1 - t))) (Icc (1 / 2) (2 / 3)) :=
      ContinuousOn.log (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => by dsimp; linarith [ht.2])
    have hly : ContinuousOn (fun t : ℝ => Real.log t) (Icc (1 / 2) (2 / 3)) :=
      ContinuousOn.log continuousOn_id (fun t ht => by linarith [ht.1])
    exact (((((continuousOn_const.mul h1).add (continuousOn_const.mul h4)).add
      (continuousOn_const.mul h5)).add (continuousOn_const.mul h6)).sub
      (continuousOn_const.mul h7)).sub
      ((continuousOn_const.sub ((continuousOn_const.mul hly).mul hlv)).add (hlv.pow 2))
  have hd : ∀ t ∈ Ioo (1 / 2 : ℝ) (2 / 3), HasDerivAt skB 0 t := by
    intro t ht
    obtain ⟨ht0, h1t, h2t1, h2mt, hb1, _, _, hb4, hb5, hb6, hb7, _⟩ := sk_arg_bounds ht
    obtain ⟨ha1, _, _, ha4, ha5, ha6, ha7⟩ := hasDerivAt_sk_args ht
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
    have h2t1_ne : 2 * t - 1 ≠ 0 := ne_of_gt h2t1
    have h2mt_ne : 2 - t ≠ 0 := ne_of_gt h2mt
    have hd1 := (hasDerivAt_Li2_comp ha1 hb1 (by positivity)).const_mul (-2 : ℝ)
    have hd4 := (hasDerivAt_Li2_comp ha4 hb4 (by positivity)).const_mul (2 : ℝ)
    have hd5 := (hasDerivAt_Li2_comp ha5 hb5 (by positivity)).const_mul (2 : ℝ)
    have hd6 := (hasDerivAt_Li2_comp ha6 hb6 (by linarith)).const_mul (2 : ℝ)
    have hd7 := (hasDerivAt_Li2_comp ha7 hb7
      (div_ne_zero (neg_ne_zero.mpr ht_ne) (by positivity))).const_mul (2 : ℝ)
    have hdv : HasDerivAt (fun s : ℝ => Real.log (2 * (1 - s))) (-1 / (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (2 : ℝ)
      exact (hlin.log (by positivity : 2 * (1 - t) ≠ 0)).congr_deriv (by field_simp [h1t_ne])
    have hdy : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
    have hdtail : HasDerivAt (fun s : ℝ => 2 * Z2 - 2 * Real.log s * Real.log (2 * (1 - s))
        + (Real.log (2 * (1 - s))) ^ 2)
        (0 - ((2 * t⁻¹) * Real.log (2 * (1 - t)) + (2 * Real.log t) * (-1 / (1 - t)))
          + 2 * Real.log (2 * (1 - t)) * (-1 / (1 - t))) t := by
      have hm1 := (hdy.const_mul (2 : ℝ)).mul hdv
      have hp1 : HasDerivAt (fun s : ℝ => (Real.log (2 * (1 - s))) ^ 2)
          (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t))) t := (hdv.pow 2).congr_deriv (by ring)
      exact ((hasDerivAt_const t (2 * Z2)).sub hm1).add hp1
    refine ((((((hd1.add hd4).add hd5).add hd6).sub hd7)).sub hdtail).congr_deriv ?_
    have e1 : 1 - 2 * (1 - t) ^ 2 / t = (2 * t - 1) * (2 - t) / t := by field_simp [ht_ne]; ring
    have e4 : 1 - 2 * (1 - t) = 2 * t - 1 := by ring
    have e5 : 1 - (1 - t) / t = (2 * t - 1) / t := by field_simp [ht_ne]; ring
    have e6 : 1 - -(1 - t) = 2 - t := by ring
    have e7 : 1 - -t / (2 * (1 - t)) = (2 - t) / (2 * (1 - t)) := by field_simp [h1t_ne]; ring
    rw [e1, e4, e5, e6, e7]
    rw [Real.log_div (by positivity) ht_ne, Real.log_mul h2t1_ne h2mt_ne,
        Real.log_div h2t1_ne ht_ne,
        Real.log_div h2mt_ne (by positivity : 2 * (1 - t) ≠ 0),
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) h1t_ne]
    field_simp [ht_ne, h1t_ne]
    ring
  have h := eq_of_continuousOn_of_hasDerivAt_zero hy.1
    (hc.mono (fun t ht => ⟨ht.1, le_trans ht.2 hy.2⟩))
    (fun t ht => hd t ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
  linarith [h0]

private lemma skS_eq_skR {y : ℝ} (hy : y ∈ Icc (1 / 2 : ℝ) (2 / 3)) : skS y = skR y := by
  have h0 : skS (1 / 2) - skR (1 / 2) = 0 := by
    dsimp [skS, skR]
    have hdup := Li3_duplication (x := 1 / 2) (by norm_num)
    norm_num [Li3_one, Real.log_one] at hdup ⊢
    linarith
  have hc : ContinuousOn (fun t => skS t - skR t) (Icc (1 / 2) (2 / 3)) := by
    have hm := fun t (ht : t ∈ Icc (1 / 2 : ℝ) (2 / 3)) => sk_arg_Icc ht
    have h1 : ContinuousOn (fun t : ℝ => Li3 (2 * (1 - t) ^ 2 / t)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.comp
        ((continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).pow 2)).div
          continuousOn_id (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).1)
    have h2 : ContinuousOn (fun t : ℝ => Li3 (t / 2)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.comp (continuousOn_id.div_const 2)
        (fun t ht => (hm t ht).2.1)
    have h3 : ContinuousOn (fun t : ℝ => Li3 (1 / (2 * t))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.comp
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).2.2.1)
    have h4 : ContinuousOn (fun t : ℝ => Li3 (2 * (1 - t))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.comp
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => (hm t ht).2.2.2.1)
    have h5 : ContinuousOn (fun t : ℝ => Li3 ((1 - t) / t)) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.comp
        ((continuousOn_const.sub continuousOn_id).div continuousOn_id
          (fun t ht => by dsimp; linarith [ht.1]))
        (fun t ht => (hm t ht).2.2.2.2.1)
    have h6 : ContinuousOn (fun t : ℝ => Li3 (-(1 - t))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.comp (continuousOn_const.sub continuousOn_id).neg
        (fun t ht => (hm t ht).2.2.2.2.2.1)
    have h7 : ContinuousOn (fun t : ℝ => Li3 (-t / (2 * (1 - t)))) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.comp
        (continuousOn_id.neg.div (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          (fun t ht => by dsimp; linarith [ht.2]))
        (fun t ht => (hm t ht).2.2.2.2.2.2.1)
    have h9 : ContinuousOn (fun t : ℝ => Li3 t) (Icc (1 / 2) (2 / 3)) :=
      continuousOn_Li3.mono (fun t ht => (hm t ht).2.2.2.2.2.2.2)
    have hlv : ContinuousOn (fun t : ℝ => Real.log (2 * (1 - t))) (Icc (1 / 2) (2 / 3)) :=
      ContinuousOn.log (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => by dsimp; linarith [ht.2])
    have hly : ContinuousOn (fun t : ℝ => Real.log t) (Icc (1 / 2) (2 / 3)) :=
      ContinuousOn.log continuousOn_id (fun t ht => by linarith [ht.1])
    have hcS : ContinuousOn skS (Icc (1 / 2) (2 / 3)) :=
      (((((((h1.add h2).add h3).sub (continuousOn_const.mul h4)).sub
        (continuousOn_const.mul h5)).sub (continuousOn_const.mul h6)).sub
        (continuousOn_const.mul h7)).sub continuousOn_const).sub (continuousOn_const.mul h9)
    have hcR : ContinuousOn skR (Icc (1 / 2) (2 / 3)) :=
      (((continuousOn_const.sub (continuousOn_const.mul hlv)).add
        (hly.mul (hlv.pow 2))).sub (continuousOn_const.mul (hlv.pow 3)))
    exact hcS.sub hcR
  have hd : ∀ t ∈ Ioo (1 / 2 : ℝ) (2 / 3), HasDerivAt (fun s => skS s - skR s) 0 t := by
    intro t ht
    obtain ⟨ht0, h1t, _, _, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb9⟩ := sk_arg_bounds ht
    obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := hasDerivAt_sk_args ht
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have h1t_ne : 1 - t ≠ 0 := ne_of_gt h1t
    have hd1 := hasDerivAt_Li3_comp ha1 hb1 (by positivity)
    have hd2 := hasDerivAt_Li3_comp ha2 hb2 (by positivity)
    have hd3 := hasDerivAt_Li3_comp ha3 hb3 (by positivity)
    have hd4 := (hasDerivAt_Li3_comp ha4 hb4 (by positivity)).const_mul (2 : ℝ)
    have hd5 := (hasDerivAt_Li3_comp ha5 hb5 (by positivity)).const_mul (2 : ℝ)
    have hd6 := (hasDerivAt_Li3_comp ha6 hb6 (by linarith)).const_mul (2 : ℝ)
    have hd7 := (hasDerivAt_Li3_comp ha7 hb7
      (div_ne_zero (neg_ne_zero.mpr ht_ne) (by positivity))).const_mul (2 : ℝ)
    have hd8 := hasDerivAt_const t (2 * Li3 (1 / 2))
    have hd9 := (hasDerivAt_Li3 hb9 ht_ne).const_mul (2 : ℝ)
    have hdS := (((((((hd1.add hd2).add hd3).sub hd4).sub hd5).sub hd6).sub hd7).sub hd8).sub hd9
    have hdv : HasDerivAt (fun s : ℝ => Real.log (2 * (1 - s))) (-1 / (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * (1 - s)) (-2) t := by
        simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (2 : ℝ)
      exact (hlin.log (by positivity : 2 * (1 - t) ≠ 0)).congr_deriv (by field_simp [h1t_ne])
    have hdy : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := Real.hasDerivAt_log ht_ne
    have hdR1 := (hasDerivAt_const t (-2 * Z3)).sub (hdv.const_mul (2 * Z2))
    have hdR2 : HasDerivAt (fun s : ℝ => Real.log s * (Real.log (2 * (1 - s))) ^ 2)
        (t⁻¹ * (Real.log (2 * (1 - t))) ^ 2
          + Real.log t * (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t)))) t :=
      (hdy.mul (hdv.pow 2)).congr_deriv (by dsimp only [Pi.pow_apply]; ring)
    have hdR3 : HasDerivAt (fun s : ℝ => (1 / 3 : ℝ) * (Real.log (2 * (1 - s))) ^ 3)
        ((1 / 3 : ℝ) * (3 * (Real.log (2 * (1 - t))) ^ 2 * (-1 / (1 - t)))) t :=
      ((hdv.pow 3).const_mul (1 / 3 : ℝ)).congr_deriv (by ring)
    have hdR := (hdR1.add hdR2).sub hdR3
    refine (hdS.sub hdR).congr_deriv ?_
    have hcomb : skA t / t + skB t / (1 - t) = 0 := by
      rw [skA_eq_zero (Ioo_subset_Icc_self ht), skB_eq_zero (Ioo_subset_Icc_self ht)]; ring
    dsimp [skA, skB] at hcomb
    have r1 : (2 * (1 - t) ^ 2 / t * (-2 / (1 - t) - 1 / t)) / (2 * (1 - t) ^ 2 / t) =
        -2 / (1 - t) - 1 / t := by field_simp [ht_ne, h1t_ne]
    have r2 : (t / 2 * (1 / t)) / (t / 2) = 1 / t := by field_simp [ht_ne]
    have r3 : (1 / (2 * t) * (-1 / t)) / (1 / (2 * t)) = -1 / t := by field_simp [ht_ne]
    have r4 : (2 * (1 - t) * (-1 / (1 - t))) / (2 * (1 - t)) = -1 / (1 - t) := by field_simp [h1t_ne]
    have r5 : ((1 - t) / t * (-1 / (1 - t) - 1 / t)) / ((1 - t) / t) =
        -1 / (1 - t) - 1 / t := by field_simp [ht_ne, h1t_ne]
    have r6 : (-(1 - t) * (-1 / (1 - t))) / -(1 - t) = -1 / (1 - t) := by field_simp [h1t_ne]
    have r7 : (-t / (2 * (1 - t)) * (1 / t + 1 / (1 - t))) / (-t / (2 * (1 - t))) =
        1 / t + 1 / (1 - t) := by field_simp [ht_ne, h1t_ne]
    rw [r1, r2, r3, r4, r5, r6, r7]
    have hdiff :
      (Li2 (2 * (1 - t) ^ 2 / t) * (-2 / (1 - t) - 1 / t) + Li2 (t / 2) * (1 / t) +
        Li2 (1 / (2 * t)) * (-1 / t) - 2 * (Li2 (2 * (1 - t)) * (-1 / (1 - t))) -
        2 * (Li2 ((1 - t) / t) * (-1 / (1 - t) - 1 / t)) -
        2 * (Li2 (-(1 - t)) * (-1 / (1 - t))) -
        2 * (Li2 (-t / (2 * (1 - t))) * (1 / t + 1 / (1 - t))) - 0 - 2 * (Li2 t / t) -
      (0 - 2 * Z2 * (-1 / (1 - t)) +
        (t⁻¹ * Real.log (2 * (1 - t)) ^ 2 + Real.log t * (2 * Real.log (2 * (1 - t)) * (-1 / (1 - t)))) -
        1 / 3 * (3 * Real.log (2 * (1 - t)) ^ 2 * (-1 / (1 - t)))))
      = ((-Li2 (2 * (1 - t) ^ 2 / t) + Li2 (t / 2) - Li2 (1 / (2 * t))
          + 2 * Li2 ((1 - t) / t) - 2 * Li2 (-t / (2 * (1 - t))) - 2 * Li2 t
          - (Real.log (2 * (1 - t))) ^ 2) / t
        + (-2 * Li2 (2 * (1 - t) ^ 2 / t) + 2 * Li2 (2 * (1 - t)) + 2 * Li2 ((1 - t) / t)
          + 2 * Li2 (-(1 - t)) - 2 * Li2 (-t / (2 * (1 - t)))
          - (2 * Z2 - 2 * Real.log t * Real.log (2 * (1 - t)) + (Real.log (2 * (1 - t))) ^ 2)) / (1 - t)) := by
      field_simp [ht_ne, h1t_ne]
      ring
    linarith [hcomb, hdiff]
  have h := eq_of_continuousOn_of_hasDerivAt_zero hy.1
    (hc.mono (fun t ht => ⟨ht.1, le_trans ht.2 hy.2⟩))
    (fun t ht => hd t ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
  linarith [h0]

/-- Key trilogarithm relation: 2 * Li3(1/3) - Li3(-1/3) = (13/6)*Z3 - Z2*log 3 + (1/6)*(log 3)^3. -/
private lemma Li3_third_relation :
    2 * Li3 (1 / 3) - Li3 (-1 / 3) = (13 / 6) * Z3 - Z2 * Real.log 3 + (1 / 6) * (Real.log 3) ^ 3 := by
  have hSK := skS_eq_skR (y := 2 / 3) (by norm_num)
  dsimp [skS, skR] at hSK
  have hL3 := Li3_landen (x := 1 / 3) (by norm_num) (by norm_num)
  have hL4 := Li3_landen (x := 1 / 4) (by norm_num) (by norm_num)
  have hdup := Li3_duplication (x := 1 / 2) (by norm_num)
  have hhalf := Li3_half
  have hlog23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hlog34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  norm_num [Li3_neg_one] at hSK hL3 hL4 hdup
  rw [hlog23] at hSK hL3
  rw [hlog13] at hL3
  rw [hlog34, hlog14] at hL4
  linarith [hSK, hL3, hL4, hdup, hhalf]

/-! ### Part 3: Explicit antiderivatives G, H and evaluation of doubleSum -/

private noncomputable def F1 (u : ℝ) : ℝ :=
  Real.log u * (Real.log (1 - u)) ^ 2 + 2 * Li2 (1 - u) * Real.log (1 - u) - 2 * Li3 (1 - u)

private noncomputable def F2 (v : ℝ) : ℝ :=
  -(Real.log v) ^ 2 * Real.log (1 - v) - 2 * Real.log v * Li2 v + 2 * Li3 v

private noncomputable def F3 (v : ℝ) : ℝ :=
  (Real.log v) ^ 2 * Real.log (1 + v) + 2 * Real.log v * Li2 (-v) - 2 * Li3 (-v)

private noncomputable def antiderivG (t : ℝ) : ℝ :=
  (1 / 4) * (-F2 ((1 - t) / (1 + t)) - F3 ((1 - t) / (1 + t)) - (1 / 2) * F1 (t ^ 2))

private noncomputable def antiderivH (t : ℝ) : ℝ :=
  -Li3 (-t) + Li2 (-t) * Real.log (1 - t) - antiderivG t

private lemma antiderivH_half_sub :
    antiderivH (1 / 2) - (5 / 8) * Z3 = (13 / 24) * Z3 := by
  dsimp [antiderivH, antiderivG, F1, F2, F3]
  -- Evaluate all rational arguments
  have hL2_half := Li2_half
  have hL2_dup := Li2_duplication (x := 1 / 2) (by norm_num)
  have hL2_refl4 := Li2_euler_reflection (x := 1 / 4) (by norm_num)
  have hL2_lan_mhalf := Li2_landen (x := -1 / 2) (by norm_num) (by norm_num)
  have hL2_lan_4 := Li2_landen (x := 1 / 4) (by norm_num) (by norm_num)
  have hL3_half := Li3_half
  have hL3_dup := Li3_duplication (x := 1 / 2) (by norm_num)
  have hL3_lan_4 := Li3_landen (x := 1 / 4) (by norm_num) (by norm_num)
  have hL3_third := Li3_third_relation
  norm_num at hL2_dup hL2_refl4 hL2_lan_mhalf hL2_lan_4 hL3_dup hL3_lan_4 ⊢
  -- Express all logs in terms of log 2 and log 3
  have hl12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hl13 : Real.log (1 / 3 : ℝ) = -Real.log 3 := by rw [one_div, Real.log_inv]
  have hl23 : Real.log (2 / 3 : ℝ) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hl32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hl14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hl34 : Real.log (3 / 4 : ℝ) = Real.log 3 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  -- Normalize -(1 / 3) vs -1 / 3, 2⁻¹ vs 1/2, etc.
  have hinv2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  have hinv3 : (3 : ℝ)⁻¹ = 1 / 3 := by norm_num
  have hinv4 : (4 : ℝ)⁻¹ = 1 / 4 := by norm_num
  simp only [hinv2, hinv3, hinv4, show -(1 / 2 : ℝ) = -1 / 2 by ring,
    show -(1 / 3 : ℝ) = -1 / 3 by ring] at *
  rw [hl12, hl13, hl23, hl43, hl14, hl34]
  rw [hl14, hl34] at hL2_refl4 hL3_lan_4
  rw [hl32] at hL2_lan_mhalf
  rw [hl34] at hL2_lan_4
  -- Eliminate Li2(1/3), Li2(-1/3), Li2(3/4), Li2(1/4), Li2(1/2)
  have eLi2_14 : Li2 (1 / 4) = Z2 - (Real.log 2) ^ 2 + 2 * Li2 (-1 / 2) := by linarith
  have eLi2_13 : Li2 (1 / 3) = -Li2 (-1 / 2) - (1 / 2) * (Real.log 3 - Real.log 2) ^ 2 := by linarith
  have eLi2_m13 : Li2 (-1 / 3) = -Z2 + (Real.log 2) ^ 2 - 2 * Li2 (-1 / 2)
      - (1 / 2) * (Real.log 3 - 2 * Real.log 2) ^ 2 := by linarith
  have eLi2_34 : Li2 (3 / 4) = (Real.log 2) ^ 2 - 2 * Li2 (-1 / 2)
      + 2 * Real.log 2 * (Real.log 3 - 2 * Real.log 2) := by linarith
  rw [eLi2_13, eLi2_m13, eLi2_34]
  -- Eliminate Li3(3/4) via hL3_lan_4 and hL3_dup and hL3_half
  have eLi3_14 : Li3 (1 / 4) = 4 * Li3 (1 / 2) + 4 * Li3 (-1 / 2) := by linarith
  have eLi3_34 : Li3 (3 / 4) = Z3 - 4 * Li3 (1 / 2) - 4 * Li3 (-1 / 2) - Li3 (-1 / 3)
      + (1 / 6) * (Real.log 3 - 2 * Real.log 2) ^ 3
      + Real.log 2 * (Real.log 3 - 2 * Real.log 2) ^ 2
      + Z2 * (Real.log 3 - 2 * Real.log 2) := by linarith
  rw [eLi3_34, hL3_half]
  -- Now only Li3(1/3) and Li3(-1/3) remain, in the exact combination 2*Li3(1/3) - Li3(-1/3)!
  have hgoal_eq :
      -Li3 (-1 / 2) + Li2 (-1 / 2) * -Real.log 2 -
        1 / 4 *
          (-(-( -Real.log 3) ^ 2 * (Real.log 2 - Real.log 3) -
              2 * -Real.log 3 * (-Li2 (-1 / 2) - 1 / 2 * (Real.log 3 - Real.log 2) ^ 2) +
              2 * Li3 (1 / 3)) -
            ((-Real.log 3) ^ 2 * (2 * Real.log 2 - Real.log 3) +
              2 * -Real.log 3 * (-Z2 + Real.log 2 ^ 2 - 2 * Li2 (-1 / 2) -
                1 / 2 * (Real.log 3 - 2 * Real.log 2) ^ 2) -
              2 * Li3 (-1 / 3)) -
            1 / 2 *
              (-2 * Real.log 2 * (Real.log 3 - 2 * Real.log 2) ^ 2 +
                2 * (Real.log 2 ^ 2 - 2 * Li2 (-1 / 2) +
                  2 * Real.log 2 * (Real.log 3 - 2 * Real.log 2)) * (Real.log 3 - 2 * Real.log 2) -
                2 * (Z3 - 4 * (7 / 8 * Z3 - 1 / 2 * Z2 * Real.log 2 + 1 / 6 * Real.log 2 ^ 3) -
                  4 * Li3 (-1 / 2) - Li3 (-1 / 3) +
                  1 / 6 * (Real.log 3 - 2 * Real.log 2) ^ 3 +
                  Real.log 2 * (Real.log 3 - 2 * Real.log 2) ^ 2 +
                  Z2 * (Real.log 3 - 2 * Real.log 2)))) -
        5 / 8 * Z3
      = (1 / 4) * (2 * Li3 (1 / 3) - Li3 (-1 / 3)) + (1 / 4) * Z2 * Real.log 3
        - (1 / 24) * (Real.log 3) ^ 3 := by ring
  linarith [hgoal_eq, hL3_third]

private lemma hasDerivAt_F1 {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F1 ((Real.log (1 - u)) ^ 2 / u) u := by
  have hu0 : u ≠ 0 := ne_of_gt hu.1
  have h1u : 1 - u ≠ 0 := by linarith [hu.2]
  have h1u_abs : |1 - u| < 1 := abs_lt.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hlu : HasDerivAt (fun s => Real.log s) u⁻¹ u := Real.hasDerivAt_log hu0
  have hl1u : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - u)) u := by
    simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).log h1u
  have hLi2 : HasDerivAt (fun s => Li2 (1 - s)) (-Real.log (1 - (1 - u)) * (-1 / (1 - u))) u :=
    hasDerivAt_Li2_comp (by simpa using (hasDerivAt_id u).const_sub (1 : ℝ)) h1u_abs h1u
  have hLi3 : HasDerivAt (fun s => Li3 (1 - s)) (Li2 (1 - u) * (-1 / (1 - u))) u :=
    hasDerivAt_Li3_comp (by simpa using (hasDerivAt_id u).const_sub (1 : ℝ)) h1u_abs h1u
  have hd1 := hlu.mul (hl1u.pow 2)
  have hd2 := (hLi2.const_mul (2 : ℝ)).mul hl1u
  have hd3 := hLi3.const_mul (2 : ℝ)
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  have hsub : 1 - (1 - u) = u := by ring
  rw [hsub]
  dsimp only [Pi.pow_apply]
  field_simp [hu0, h1u]
  ring

private lemma hasDerivAt_F2 {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F2 ((Real.log v) ^ 2 / (1 - v)) v := by
  have hv0 : v ≠ 0 := ne_of_gt hv.1
  have h1v : 1 - v ≠ 0 := by linarith [hv.2]
  have hv_abs : |v| < 1 := abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
  have hlv : HasDerivAt (fun s => Real.log s) v⁻¹ v := Real.hasDerivAt_log hv0
  have hl1v : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - v)) v := by
    simpa using ((hasDerivAt_id v).const_sub (1 : ℝ)).log h1v
  have hLi2 : HasDerivAt Li2 (-Real.log (1 - v) / v) v := hasDerivAt_Li2 hv_abs hv0
  have hLi3 : HasDerivAt Li3 (Li2 v / v) v := hasDerivAt_Li3 hv_abs hv0
  have hd1 := (hlv.pow 2).neg.mul hl1v
  have hd2 := (hlv.const_mul (2 : ℝ)).mul hLi2
  have hd3 := hLi3.const_mul (2 : ℝ)
  refine ((hd1.sub hd2).add hd3).congr_deriv ?_
  dsimp only [Pi.neg_apply, Pi.pow_apply]
  field_simp [hv0, h1v]
  ring

private lemma hasDerivAt_F3 {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt F3 ((Real.log v) ^ 2 / (1 + v)) v := by
  have hv0 : v ≠ 0 := ne_of_gt hv.1
  have h1v : 1 + v ≠ 0 := by linarith [hv.1]
  have hmv_abs : |-v| < 1 := by rw [abs_neg]; exact abs_lt.mpr ⟨by linarith [hv.1], hv.2⟩
  have hlv : HasDerivAt (fun s => Real.log s) v⁻¹ v := Real.hasDerivAt_log hv0
  have hl1v : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + v)) v := by
    simpa using ((hasDerivAt_id v).const_add (1 : ℝ)).log h1v
  have hLi2 : HasDerivAt (fun s => Li2 (-s)) (-Real.log (1 - -v) * (-1 / -v)) v :=
    hasDerivAt_Li2_comp (hasDerivAt_id v).neg hmv_abs (neg_ne_zero.mpr hv0)
  have hLi3 : HasDerivAt (fun s => Li3 (-s)) (Li2 (-v) * (-1 / -v)) v :=
    hasDerivAt_Li3_comp (hasDerivAt_id v).neg hmv_abs (neg_ne_zero.mpr hv0)
  have hd1 := (hlv.pow 2).mul hl1v
  have hd2 := (hlv.const_mul (2 : ℝ)).mul hLi2
  have hd3 := hLi3.const_mul (2 : ℝ)
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  have hadd : 1 - -v = 1 + v := by ring
  rw [hadd]
  dsimp only [Pi.pow_apply]
  field_simp [hv0, h1v]
  ring

private lemma hasDerivAt_antiderivG {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt antiderivG (-Real.log (1 - t) * Real.log (1 + t) / t) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have h1mt : 0 < 1 - t := by linarith
  have h1pt : 0 < 1 + t := by linarith
  have h1mt_ne : 1 - t ≠ 0 := ne_of_gt h1mt
  have h1pt_ne : 1 + t ≠ 0 := ne_of_gt h1pt
  set w : ℝ := (1 - t) / (1 + t)
  have hwI : w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos h1mt h1pt, (div_lt_one h1pt).mpr (by linarith)⟩
  have ht2I : t ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos ht0, by nlinarith⟩
  have hdw : HasDerivAt (fun s : ℝ => (1 - s) / (1 + s)) (-2 / (1 + t) ^ 2) t := by
    have hn : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    exact (hn.div hd h1pt_ne).congr_deriv (by field_simp [h1pt_ne]; ring)
  have hdt2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hF2 := ((hasDerivAt_F2 hwI).comp (h := fun s : ℝ => (1 - s) / (1 + s)) t hdw).neg
  have hF3 := (hasDerivAt_F3 hwI).comp (h := fun s : ℝ => (1 - s) / (1 + s)) t hdw
  have hF1 := ((hasDerivAt_F1 ht2I).comp (h := fun s : ℝ => s ^ 2) t hdt2).const_mul (1 / 2 : ℝ)
  refine (((hF2.sub hF3).sub hF1).const_mul (1 / 4 : ℝ)).congr_deriv ?_
  have h1mw : 1 - w = 2 * t / (1 + t) := by dsimp [w]; field_simp [h1pt_ne]; ring
  have h1pw : 1 + w = 2 / (1 + t) := by dsimp [w]; field_simp [h1pt_ne]; ring
  have h1mt2 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  have hlogw : Real.log w = Real.log (1 - t) - Real.log (1 + t) :=
    Real.log_div h1mt_ne h1pt_ne
  have hlog1mt2 : Real.log (1 - t ^ 2) = Real.log (1 - t) + Real.log (1 + t) := by
    rw [h1mt2, Real.log_mul h1mt_ne h1pt_ne]
  rw [h1mw, h1pw, hlogw, hlog1mt2]
  field_simp [ht_ne, h1pt_ne]
  ring

private lemma hasDerivAt_antiderivH {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt antiderivH (-Li2 (-t) / (t * (1 - t))) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht_ne : t ≠ 0 := ne_of_gt ht0
  have h1mt_ne : 1 - t ≠ 0 := by linarith
  have hmt_abs : |-t| < 1 := by rw [abs_neg, abs_of_pos ht0]; exact ht1
  have h1 := (hasDerivAt_Li3_comp (hasDerivAt_id t).neg hmt_abs (neg_ne_zero.mpr ht_ne)).neg
  have hLi2 := hasDerivAt_Li2_comp (hasDerivAt_id t).neg hmt_abs (neg_ne_zero.mpr ht_ne)
  have hl1mt : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log h1mt_ne
  have h2 := hLi2.mul hl1mt
  have h3 := hasDerivAt_antiderivG ht
  refine ((h1.add h2).sub h3).congr_deriv ?_
  simp only [Pi.neg_apply, id_eq]
  have hadd : 1 - -t = 1 + t := by ring
  rw [hadd]
  field_simp [ht_ne, h1mt_ne]
  ring

private lemma tendsto_F1_nhdsGT_zero : Tendsto F1 (𝓝[>] 0) (𝓝 (-2 * Z3)) := by
  have h1 : Tendsto (fun u : ℝ => Real.log u * (Real.log (1 - u)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa [mul_comm] using tendsto_log_one_sub_sq_mul_log_nhdsGT_zero
  have hlog1 : Tendsto (fun u : ℝ => Real.log (1 - u)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => Real.log (1 - u)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    simpa [Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hLi2 : Tendsto (fun u : ℝ => Li2 (1 - u)) (𝓝[>] 0) (𝓝 Z2) :=
    tendsto_Li2_nhdsLT_one.comp tendsto_one_sub_nhdsGT_zero
  have h2 : Tendsto (fun u : ℝ => 2 * Li2 (1 - u) * Real.log (1 - u)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hLi2.const_mul (2 : ℝ)).mul hlog1
  have hLi3 : Tendsto (fun u : ℝ => Li3 (1 - u)) (𝓝[>] 0) (𝓝 Z3) :=
    tendsto_Li3_nhdsLT_one.comp tendsto_one_sub_nhdsGT_zero
  have h3 : Tendsto (fun u : ℝ => 2 * Li3 (1 - u)) (𝓝[>] 0) (𝓝 (2 * Z3)) :=
    hLi3.const_mul (2 : ℝ)
  have htot := (h1.add h2).sub h3
  rw [show (0 + 0 - 2 * Z3 : ℝ) = -2 * Z3 by ring] at htot
  exact htot

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun v : ℝ => (1 : ℝ) - v) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun v : ℝ => (1 : ℝ) - v) (𝓝 1) (𝓝 ((1 : ℝ) - 1)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with v hv
    show 0 < 1 - v
    linarith [show v < 1 from hv]

private lemma tendsto_F2_nhdsLT_one : Tendsto F2 (𝓝[<] 1) (𝓝 (2 * Z3)) := by
  have h1 : Tendsto (fun v : ℝ => -(Real.log v) ^ 2 * Real.log (1 - v)) (𝓝[<] 1) (𝓝 0) := by
    have hcomp := (tendsto_log_one_sub_sq_mul_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one).neg
    simp only [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with v
    simp only [Function.comp_apply, sub_sub_cancel]
    ring
  have hlogv : Tendsto (fun v : ℝ => Real.log v) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    simpa [Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun v : ℝ => 2 * Real.log v * Li2 v) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hlogv.const_mul (2 : ℝ)).mul tendsto_Li2_nhdsLT_one
  have h3 : Tendsto (fun v : ℝ => 2 * Li3 v) (𝓝[<] 1) (𝓝 (2 * Z3)) :=
    tendsto_Li3_nhdsLT_one.const_mul (2 : ℝ)
  have htot := (h1.sub h2).add h3
  rw [show (0 - 0 + 2 * Z3 : ℝ) = 2 * Z3 by ring] at htot
  exact htot

private lemma tendsto_F3_nhdsLT_one : Tendsto F3 (𝓝[<] 1) (𝓝 ((3 / 2) * Z3)) := by
  have hlogv : Tendsto (fun v : ℝ => Real.log v) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    simpa [Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hlog1v : Tendsto (fun v : ℝ => Real.log (1 + v)) (𝓝[<] 1) (𝓝 (Real.log 2)) := by
    have hc : ContinuousAt (fun v : ℝ => Real.log (1 + v)) 1 :=
      (continuousAt_const.add continuousAt_id).log (by norm_num)
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun v : ℝ => (Real.log v) ^ 2 * Real.log (1 + v)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hlogv.pow 2).mul hlog1v
  have hneg : Tendsto (fun v : ℝ => -v) (𝓝[<] 1) (𝓝[>] (-1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_id.neg.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      show -1 < -v
      linarith [show v < 1 from hv]
  have hLi2m : Tendsto (fun v : ℝ => Li2 (-v)) (𝓝[<] 1) (𝓝 (Li2 (-1))) := by
    have hc : ContinuousWithinAt Li2 (Icc (-1) 1) (-1) := continuousOn_Li2 (-1) (by norm_num)
    have hlim : Tendsto Li2 (𝓝[>] (-1)) (𝓝 (Li2 (-1))) := by
      refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
    exact hlim.comp hneg
  have h2 : Tendsto (fun v : ℝ => 2 * Real.log v * Li2 (-v)) (𝓝[<] 1) (𝓝 0) := by
    simpa using (hlogv.const_mul (2 : ℝ)).mul hLi2m
  have hLi3m : Tendsto (fun v : ℝ => Li3 (-v)) (𝓝[<] 1) (𝓝 (-(3 / 4) * Z3)) :=
    tendsto_Li3_nhdsGT_neg_one.comp hneg
  have h3 : Tendsto (fun v : ℝ => 2 * Li3 (-v)) (𝓝[<] 1) (𝓝 (-(3 / 2) * Z3)) := by
    have h := hLi3m.const_mul (2 : ℝ)
    rw [show (2 * (-(3 / 4) * Z3) : ℝ) = -(3 / 2) * Z3 by ring] at h
    exact h
  have htot := (h1.add h2).sub h3
  rw [show (0 + 0 - -(3 / 2) * Z3 : ℝ) = (3 / 2) * Z3 by ring] at htot
  exact htot

private lemma tendsto_antiderivG_nhdsGT_zero :
    Tendsto antiderivG (𝓝[>] 0) (𝓝 (-(5 / 8) * Z3)) := by
  have hw : Tendsto (fun t : ℝ => (1 - t) / (1 + t)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun t : ℝ => (1 - t) / (1 + t)) 0 :=
        (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
          (by norm_num)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      show (1 - t) / (1 + t) < 1
      have hpos : 0 < 1 + t := by linarith [show (0 : ℝ) < t from ht]
      rw [div_lt_one hpos]; linarith [show (0 : ℝ) < t from ht]
  have ht2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sq_pos_of_pos (show (0 : ℝ) < t from ht)
  have h1 : Tendsto (fun t : ℝ => -F2 ((1 - t) / (1 + t))) (𝓝[>] 0) (𝓝 (-(2 * Z3))) :=
    (tendsto_F2_nhdsLT_one.comp hw).neg
  have h2 : Tendsto (fun t : ℝ => F3 ((1 - t) / (1 + t))) (𝓝[>] 0) (𝓝 ((3 / 2) * Z3)) :=
    tendsto_F3_nhdsLT_one.comp hw
  have h3 : Tendsto (fun t : ℝ => (1 / 2 : ℝ) * F1 (t ^ 2)) (𝓝[>] 0) (𝓝 ((1 / 2) * (-2 * Z3))) :=
    (tendsto_F1_nhdsGT_zero.comp ht2).const_mul (1 / 2 : ℝ)
  have htot := ((h1.sub h2).sub h3).const_mul (1 / 4 : ℝ)
  rw [show ((1 / 4 : ℝ) * (-(2 * Z3) - (3 / 2) * Z3 - (1 / 2) * (-2 * Z3))) = -(5 / 8) * Z3 by
    ring] at htot
  exact htot

private lemma tendsto_antiderivH_nhdsGT_zero :
    Tendsto antiderivH (𝓝[>] 0) (𝓝 ((5 / 8) * Z3)) := by
  have h1 : Tendsto (fun t : ℝ => -Li3 (-t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => -Li3 (-t)) 0 :=
      ((continuousAt_Li3 (by norm_num : |-(0 : ℝ)| < 1)).comp continuousAt_id.neg).neg
    simpa [Li3_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t : ℝ => Li2 (-t) * Real.log (1 - t)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => Li2 (-t) * Real.log (1 - t)) 0 :=
      ((continuousAt_Li2 (by norm_num : |-(0 : ℝ)| < 1)).comp continuousAt_id.neg).mul
        ((continuousAt_const.sub continuousAt_id).log (by norm_num))
    simpa [Li2_zero, Real.log_one] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have htot := (h1.add h2).sub tendsto_antiderivG_nhdsGT_zero
  rw [show (0 + 0 - -(5 / 8) * Z3 : ℝ) = (5 / 8) * Z3 by ring] at htot
  exact htot

private lemma continuousAt_antiderivG {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt antiderivG t := (hasDerivAt_antiderivG ht).continuousAt

private lemma continuousAt_antiderivH {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt antiderivH t := (hasDerivAt_antiderivH ht).continuousAt

/-- Smooth integrand on [0, 1/2] agreeing with -Li2(-t) / (t * (1 - t)) on (0, 1/2]. -/
private noncomputable def dsIntegrand (t : ℝ) : ℝ :=
  (∑' k : ℕ, (-1 : ℝ) ^ k * t ^ k / ((k : ℝ) + 1) ^ 2) / (1 - t)

private lemma dsIntegrand_eq {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    dsIntegrand t = -Li2 (-t) / (t * (1 - t)) := by
  have ht0 : t ≠ 0 := ne_of_gt ht.1
  have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
  dsimp [dsIntegrand, Li2]
  have hLi2 : (∑' k : ℕ, (-t) ^ (k + 1) / ((k : ℝ) + 1) ^ 2) =
      (-t) * ∑' k : ℕ, (-1 : ℝ) ^ k * t ^ k / ((k : ℝ) + 1) ^ 2 := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [neg_pow, pow_succ]
    ring
  rw [hLi2]
  field_simp [ht0, h1mt]

private lemma continuousOn_dsIntegrand : ContinuousOn dsIntegrand (Icc (0 : ℝ) (1 / 2)) := by
  have hc_num : ContinuousOn (fun t : ℝ => ∑' k : ℕ, (-1 : ℝ) ^ k * t ^ k / ((k : ℝ) + 1) ^ 2)
      (Icc (0 : ℝ) (1 / 2)) := by
    refine continuousOn_tsum (u := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) ^ 2)
      (fun k => ((continuous_const.mul (continuous_pow k)).div_const _).continuousOn)
      summable_one_div_add_one_sq (fun k t ht => ?_)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_pow]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [abs_of_pos hpos, abs_of_nonneg ht.1]
    gcongr
    exact pow_le_one₀ ht.1 (by linarith [ht.2])
  exact hc_num.div (continuousOn_const.sub continuousOn_id) (fun t ht => by dsimp; linarith [ht.2])

private lemma integral_dsIntegrand :
    ∫ t in (0 : ℝ)..(1 / 2), dsIntegrand t = (13 / 24) * Z3 := by
  have hint : IntervalIntegrable dsIntegrand volume (0 : ℝ) (1 / 2) :=
    continuousOn_dsIntegrand.intervalIntegrable_of_Icc (by norm_num)
  have hFTC : ∫ t in (0 : ℝ)..(1 / 2), dsIntegrand t = antiderivH (1 / 2) - (5 / 8) * Z3 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num)
      (fun t ht => ?_) hint tendsto_antiderivH_nhdsGT_zero ?_
    · rw [dsIntegrand_eq ⟨ht.1, by linarith [ht.2]⟩]
      exact hasDerivAt_antiderivH ⟨ht.1, by linarith [ht.2]⟩
    · exact (continuousAt_antiderivH (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  rw [hFTC, antiderivH_half_sub]

private lemma doubleSum_eq_integral :
    OMA.S_arxiv_2004_06232.doubleSum = ∫ t in (0 : ℝ)..(1 / 2), dsIntegrand t := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  set μ := volume.restrict (Ioc (0 : ℝ) (1 / 2))
  -- Step 1: For each k, evaluate inner sum via dominated convergence on Ioc 0 (1/2)
  have hinner : ∀ k : ℕ,
      (∑' i : ℕ, (1 : ℝ) / (((k : ℝ) + 1 + i) * (2 : ℝ) ^ (k + 1 + i))) =
      ∫ t, t ^ k / (1 - t) ∂μ := by
    intro k
    have hsum : HasSum (fun i : ℕ => ∫ t, t ^ (k + i) ∂μ) (∫ t, t ^ k / (1 - t) ∂μ) := by
      refine MeasureTheory.hasSum_integral_of_dominated_convergence
        (bound := fun i _ => (1 / 2 : ℝ) ^ i)
        (fun i => (continuous_pow (k + i)).aestronglyMeasurable)
        (fun i => ?_) ?_ ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_pow, abs_of_pos ht.1, pow_add]
        have htk : t ^ k ≤ 1 := pow_le_one₀ ht.1.le (by linarith [ht.2])
        have hti : t ^ i ≤ (1 / 2 : ℝ) ^ i := pow_le_pow_left₀ ht.1.le ht.2 i
        nlinarith [pow_nonneg ht.1.le i, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) i]
      · exact ae_of_all _ (fun _ => summable_geometric_of_lt_one (by norm_num) (by norm_num))
      · exact integrable_const _
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hg := (hasSum_geometric_of_lt_one ht.1.le (by linarith [ht.2])).mul_left (t ^ k)
        have heq : (fun i : ℕ => t ^ (k + i)) = fun i => t ^ k * t ^ i := by ext i; rw [pow_add]
        rw [heq, div_eq_mul_inv]
        exact hg
    have hterm : ∀ i : ℕ, ∫ t, t ^ (k + i) ∂μ =
        (1 : ℝ) / (((k : ℝ) + 1 + i) * (2 : ℝ) ^ (k + 1 + i)) := by
      intro i
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), integral_pow]
      have hne : ((k + i : ℕ) : ℝ) + 1 ≠ 0 := by positivity
      have hexp : k + i + 1 = k + 1 + i := by omega
      rw [zero_pow (by omega), sub_zero, hexp, one_div_pow]
      push_cast
      field_simp
      ring
    rw [← hsum.tsum_eq]
    congr 1; ext i
    exact (hterm i).symm
  -- Step 2: Outer sum via dominated convergence on Ioc 0 (1/2)
  have houter : HasSum
      (fun k : ℕ => ∫ t, ((-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) * (t ^ k / (1 - t)) ∂μ)
      (∫ t, dsIntegrand t ∂μ) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (bound := fun k _ => (2 : ℝ) / ((k : ℝ) + 1) ^ 2)
      (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · refine ((continuousOn_const.mul ((continuousOn_pow k).div
        (continuousOn_const.sub continuousOn_id) (fun t ht => by dsimp; linarith [ht.2])))).aestronglyMeasurable
        measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_pow, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1),
          abs_of_pos ht.1, abs_of_pos (by linarith [ht.2] : 0 < 1 - t)]
      have htk : t ^ k ≤ 1 := pow_le_one₀ ht.1.le (by linarith [ht.2])
      have h1mt : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have hdiv : t ^ k / (1 - t) ≤ 2 := by
        rw [div_le_iff₀ (by linarith [ht.2])]; linarith
      calc 1 / ((k : ℝ) + 1) ^ 2 * (t ^ k / (1 - t))
          ≤ 1 / ((k : ℝ) + 1) ^ 2 * 2 := by gcongr
        _ = 2 / ((k : ℝ) + 1) ^ 2 := by ring
    · refine ae_of_all _ (fun _ => ?_)
      have heq : (fun k : ℕ => (2 : ℝ) / ((k : ℝ) + 1) ^ 2) =
          fun k : ℕ => (2 : ℝ) * (1 / ((k : ℝ) + 1) ^ 2) := by ext k; ring
      rw [heq]
      exact summable_one_div_add_one_sq.mul_left (2 : ℝ)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hs : Summable (fun k : ℕ => (-1 : ℝ) ^ k * t ^ k / ((k : ℝ) + 1) ^ 2) := by
        refine Summable.of_norm_bounded summable_one_div_add_one_sq (fun k => ?_)
        rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_pow, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1), abs_of_pos ht.1]
        gcongr
        exact pow_le_one₀ ht.1.le (by linarith [ht.2])
      have heq : (fun k : ℕ => (-1 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2 * (t ^ k / (1 - t))) =
          fun k : ℕ => (-1 : ℝ) ^ k * t ^ k / ((k : ℝ) + 1) ^ 2 / (1 - t) := by ext k; ring
      rw [heq]
      exact hs.hasSum.div_const (1 - t)
  rw [OMA.S_arxiv_2004_06232.doubleSum, ← houter.tsum_eq]
  congr 1; ext k
  rw [tsum_mul_left, hinner k, integral_const_mul]

private lemma doubleSum_eval :
    OMA.S_arxiv_2004_06232.doubleSum = (13 / 24) * Z3 := by
  rw [doubleSum_eq_integral, integral_dsIntegrand]

/-! ### Part 4: Evaluation of tripleIntegral via Tonelli/Fubini and FTC -/

private noncomputable def K1 (u : ℝ) : ℝ :=
  Real.log u * Li2 (-1 / u) + Li3 (-1 / u)

private lemma hasDerivAt_K1 {u : ℝ} (hu : 1 < u) :
    HasDerivAt K1 (Real.log u * (Real.log (u + 1) - Real.log u) / u) u := by
  have hu0 : 0 < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have h1u : 0 < u + 1 := by linarith
  have h1u_ne : u + 1 ≠ 0 := ne_of_gt h1u
  have harg_abs : |-1 / u| < 1 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hu0, div_lt_one hu0]; exact hu
  have harg_ne : -1 / u ≠ 0 := div_ne_zero (by norm_num) hu_ne
  have harg_deriv : HasDerivAt (fun s : ℝ => -1 / s) (1 / u ^ 2) u := by
    have h := (hasDerivAt_const u (-1 : ℝ)).div (hasDerivAt_id u) hu_ne
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hlu : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu_ne
  have hLi2 : HasDerivAt (fun s : ℝ => Li2 (-1 / s))
      (-Real.log (1 - -1 / u) * ((1 / u ^ 2) / (-1 / u))) u :=
    hasDerivAt_Li2_comp harg_deriv harg_abs harg_ne
  have hLi3 : HasDerivAt (fun s : ℝ => Li3 (-1 / s))
      (Li2 (-1 / u) * ((1 / u ^ 2) / (-1 / u))) u :=
    hasDerivAt_Li3_comp harg_deriv harg_abs harg_ne
  refine ((hlu.mul hLi2).add hLi3).congr_deriv ?_
  have h1m : 1 - -1 / u = (u + 1) / u := by field_simp [hu_ne]; ring
  rw [h1m, Real.log_div h1u_ne hu_ne]
  field_simp [hu_ne]
  ring

private lemma tendsto_K1_nhdsGT_one : Tendsto K1 (𝓝[>] 1) (𝓝 (Li3 (-1))) := by
  have harg : Tendsto (fun u : ℝ => -1 / u) (𝓝[>] 1) (𝓝[>] (-1)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun u : ℝ => -1 / u) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      show -1 < -1 / u
      have hu1 : 1 < u := hu
      rw [lt_div_iff₀ (by linarith : 0 < u)]
      linarith
  have hLi2 : Tendsto (fun u : ℝ => Li2 (-1 / u)) (𝓝[>] 1) (𝓝 (Li2 (-1))) := by
    have hc : ContinuousWithinAt Li2 (Icc (-1) 1) (-1) := continuousOn_Li2 (-1) (by norm_num)
    have hlim : Tendsto Li2 (𝓝[>] (-1)) (𝓝 (Li2 (-1))) := by
      refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
    exact hlim.comp harg
  have hlu : Tendsto Real.log (𝓝[>] 1) (𝓝 0) := by
    simpa [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.mono_left
      nhdsWithin_le_nhds
  have hLi3 : Tendsto (fun u : ℝ => Li3 (-1 / u)) (𝓝[>] 1) (𝓝 (-(3 / 4) * Z3)) :=
    tendsto_Li3_nhdsGT_neg_one.comp harg
  have htot := (hlu.mul hLi2).add hLi3
  rw [zero_mul, zero_add, ← Li3_neg_one] at htot
  exact htot

private lemma integral_part1 :
    ∫ u in Ioc (1 : ℝ) 2, Real.log u * (Real.log (u + 1) - Real.log u) / u =
      Real.log 2 * Li2 (-1 / 2) + Li3 (-1 / 2) - Li3 (-1) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  have hint : IntervalIntegrable
      (fun u : ℝ => Real.log u * (Real.log (u + 1) - Real.log u) / u) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
    have hl1 : ContinuousOn (fun u : ℝ => Real.log u) (Icc 1 2) :=
      ContinuousOn.log continuousOn_id (fun u hu => by linarith [hu.1])
    have hl2 : ContinuousOn (fun u : ℝ => Real.log (u + 1)) (Icc 1 2) :=
      ContinuousOn.log (continuousOn_id.add continuousOn_const) (fun u hu => by dsimp; linarith [hu.1])
    exact (hl1.mul (hl2.sub hl1)).div continuousOn_id (fun u hu => by linarith [hu.1])
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (1 : ℝ) < 2)
    (fun u hu => hasDerivAt_K1 hu.1) hint tendsto_K1_nhdsGT_one
    ((hasDerivAt_K1 (by norm_num : (1 : ℝ) < 2)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hFTC]
  dsimp [K1]

private lemma hasDerivAt_neg_antiderivG_inv {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun s : ℝ => -antiderivG (1 / s))
      ((Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u) u := by
  have hu0 : 0 < u := by linarith
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have hum1 : 0 < u - 1 := by linarith
  have hup1 : 0 < u + 1 := by linarith
  have hinvI : 1 / u ∈ Ioo (0 : ℝ) 1 := ⟨div_pos one_pos hu0, (div_lt_one hu0).mpr hu⟩
  have hdinv : HasDerivAt (fun s : ℝ => (1 : ℝ) / s) (-1 / u ^ 2) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).div (hasDerivAt_id u) hu_ne
    exact h.congr_deriv (by simp only [id_eq]; ring)
  have hcomp := ((hasDerivAt_antiderivG hinvI).comp (h := fun s : ℝ => (1 : ℝ) / s) u hdinv).neg
  refine hcomp.congr_deriv ?_
  have e1 : 1 - 1 / u = (u - 1) / u := by field_simp [hu_ne]
  have e2 : 1 + 1 / u = (u + 1) / u := by field_simp [hu_ne]
  rw [e1, e2, Real.log_div (ne_of_gt hum1) hu_ne, Real.log_div (ne_of_gt hup1) hu_ne]
  field_simp [hu_ne]
  ring

private lemma tendsto_neg_antiderivG_inv_atTop :
    Tendsto (fun u : ℝ => -antiderivG (1 / u)) atTop (𝓝 ((5 / 8) * Z3)) := by
  have hinv : Tendsto (fun u : ℝ => (1 : ℝ) / u) atTop (𝓝[>] 0) := by
    simpa [one_div] using (tendsto_inv_atTop_nhdsGT_zero : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝[>] 0))
  have h := (tendsto_antiderivG_nhdsGT_zero.comp hinv).neg
  rw [show -(-(5 / 8) * Z3) = (5 / 8) * Z3 by ring] at h
  exact h

private lemma part2_nonneg {u : ℝ} (hu : 1 < u) :
    0 ≤ (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u := by
  have h1 : 0 ≤ Real.log u - Real.log (u - 1) :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  have h2 : 0 ≤ Real.log (u + 1) - Real.log u :=
    sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
  positivity

private lemma integrableOn_part2 :
    IntegrableOn
      (fun u : ℝ => (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u)
      (Ioi 2) volume :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_neg_antiderivG_inv (by norm_num : (1 : ℝ) < 2)).continuousAt.continuousWithinAt
    (fun u hu => hasDerivAt_neg_antiderivG_inv (by linarith [show (2 : ℝ) < u from hu]))
    (fun u hu => part2_nonneg (by linarith [show (2 : ℝ) < u from hu]))
    tendsto_neg_antiderivG_inv_atTop

private lemma integral_part2 :
    ∫ u in Ioi (2 : ℝ), (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u =
      (5 / 8) * Z3 + antiderivG (1 / 2) := by
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_neg_antiderivG_inv (by norm_num : (1 : ℝ) < 2)).continuousAt.continuousWithinAt
    (fun u hu => hasDerivAt_neg_antiderivG_inv (by linarith [show (2 : ℝ) < u from hu]))
    (fun u hu => part2_nonneg (by linarith [show (2 : ℝ) < u from hu]))
    tendsto_neg_antiderivG_inv_atTop
  linarith

private noncomputable def kernelK (x u : ℝ) : ℝ :=
  if x < u ∧ u ≤ x + 1 then (Real.log (u + 1) - Real.log u) / (x * u) else 0

private noncomputable def swappedH (u : ℝ) : ℝ :=
  if u ≤ 2 then Real.log u * (Real.log (u + 1) - Real.log u) / u
  else (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u

private lemma kernelK_nonneg {x u : ℝ} (hx : 1 < x) (hu : 1 < u) : 0 ≤ kernelK x u := by
  dsimp [kernelK]
  split_ifs
  · have hlog : 0 ≤ Real.log (u + 1) - Real.log u :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
    positivity
  · exact le_rfl

private lemma triple_inner_z {x y : ℝ} (hx : 1 < x) (hy : 0 ≤ y) :
    ∫ z in (0 : ℝ)..1, 1 / (x * (x + y) * (x + y + z)) =
      (Real.log (x + y + 1) - Real.log (x + y)) / (x * (x + y)) := by
  have hx0 : 0 < x := by linarith
  have hxy : 0 < x + y := by linarith
  have hc : ContinuousOn (fun z : ℝ => 1 / (x * (x + y) * (x + y + z))) (Icc 0 1) := by
    refine continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
      (fun z hz => ?_)
    dsimp
    have hxyz : 0 < x + y + z := by linarith [hz.1]
    positivity
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun z : ℝ => Real.log (x + y + z) / (x * (x + y)))
    (a := 0) (b := 1) (fun z hz => ?_) (hc.intervalIntegrable_of_Icc (by norm_num))
  · simpa [add_zero, sub_div] using hFTC
  · rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hz
    have hxyz : 0 < x + y + z := by linarith [hz.1]
    have hd : HasDerivAt (fun s : ℝ => x + y + s) 1 z := by
      simpa using (hasDerivAt_id z).const_add (x + y)
    have hlog := (hd.log (ne_of_gt hxyz)).div_const (x * (x + y))
    exact hlog.congr_deriv (by field_simp [ne_of_gt hx0, ne_of_gt hxy, ne_of_gt hxyz])

private lemma triple_inner_yz {x : ℝ} (hx : 1 < x) :
    (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, 1 / (x * (x + y) * (x + y + z))) =
      ∫ u in Ioi (1 : ℝ), kernelK x u := by
  have hcongr : (∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1, 1 / (x * (x + y) * (x + y + z))) =
      ∫ y in (0 : ℝ)..1, (Real.log (x + y + 1) - Real.log (x + y)) / (x * (x + y)) := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact triple_inner_z hx hy.1
  rw [hcongr]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun u : ℝ => (Real.log (u + 1) - Real.log u) / (x * u)) x (a := 0) (b := 1)
  simp only [add_zero] at hshift
  rw [hshift, intervalIntegral.integral_of_le (by linarith : x ≤ x + 1)]
  have hsub : Ioi (1 : ℝ) ∩ Ioc x (x + 1) = Ioc x (x + 1) :=
    inter_eq_right.mpr (fun u hu => lt_trans hx hu.1)
  rw [← hsub, ← MeasureTheory.setIntegral_indicator measurableSet_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  simp [kernelK, Set.indicator, Set.mem_Ioc]

private lemma integral_kernelK_x {u : ℝ} (hu : 1 < u) :
    ∫ x in Ioi (1 : ℝ), kernelK x u = swappedH u := by
  have hlog_eq : ∀ x : ℝ, (Real.log (u + 1) - Real.log u) / (x * u) =
      ((Real.log (u + 1) - Real.log u) / u) * x⁻¹ := by
    intro x; ring
  by_cases hu2 : u ≤ 2
  · have hset : Ioi (1 : ℝ) ∩ {x : ℝ | x < u ∧ u ≤ x + 1} = Ioo 1 u := by
      ext x
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, h2, by linarith⟩
    have hind : (fun x : ℝ => kernelK x u) =
        ({x : ℝ | x < u ∧ u ≤ x + 1}).indicator
          (fun x => (Real.log (u + 1) - Real.log u) / (x * u)) := by
      ext x; simp [kernelK, Set.indicator]
    have hmeas : MeasurableSet {x : ℝ | x < u ∧ u ≤ x + 1} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    rw [hind, MeasureTheory.setIntegral_indicator hmeas, hset,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hu.le]
    simp_rw [hlog_eq]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (by linarith)]
    simp only [div_one, swappedH, hu2, ite_true]
    ring
  · have hu2' : 2 < u := not_le.mp hu2
    have hset : Ioi (1 : ℝ) ∩ {x : ℝ | x < u ∧ u ≤ x + 1} = Ico (u - 1) u := by
      ext x
      constructor
      · rintro ⟨_, h2, h3⟩; exact ⟨by linarith, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨show (1 : ℝ) < x by linarith, h2, by linarith⟩
    have hind : (fun x : ℝ => kernelK x u) =
        ({x : ℝ | x < u ∧ u ≤ x + 1}).indicator
          (fun x => (Real.log (u + 1) - Real.log u) / (x * u)) := by
      ext x; simp [kernelK, Set.indicator]
    have hmeas : MeasurableSet {x : ℝ | x < u ∧ u ≤ x + 1} :=
      (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add measurable_const))
    rw [hind, MeasureTheory.setIntegral_indicator hmeas, hset,
        MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : u - 1 ≤ u)]
    simp_rw [hlog_eq]
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by linarith : 0 < u - 1) (by linarith : 0 < u),
        Real.log_div (by linarith) (by linarith)]
    simp only [swappedH, not_le.mpr hu2', ite_false]
    ring

private lemma integrableOn_swappedH : IntegrableOn swappedH (Ioi (1 : ℝ)) volume := by
  have hunion : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h; rcases le_or_gt u 2 with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr h2
    · rintro (⟨h, _⟩ | h); exact h; linarith
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · have hc : ContinuousOn (fun u : ℝ => Real.log u * (Real.log (u + 1) - Real.log u) / u)
        (Icc 1 2) := by
      have hl1 : ContinuousOn (fun u : ℝ => Real.log u) (Icc 1 2) :=
        ContinuousOn.log continuousOn_id (fun u hu => by linarith [hu.1])
      have hl2 : ContinuousOn (fun u : ℝ => Real.log (u + 1)) (Icc 1 2) :=
        ContinuousOn.log (continuousOn_id.add continuousOn_const) (fun u hu => by dsimp; linarith [hu.1])
      exact (hl1.mul (hl2.sub hl1)).div continuousOn_id (fun u hu => by linarith [hu.1])
    refine (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun u hu => ?_)
      measurableSet_Ioc
    simp [swappedH, hu.2]
  · refine integrableOn_part2.congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp [swappedH, not_le.mpr (show (2 : ℝ) < u from hu)]

private lemma integral_swappedH :
    ∫ u in Ioi (1 : ℝ), swappedH u =
      (Real.log 2 * Li2 (-1 / 2) + Li3 (-1 / 2) - Li3 (-1))
        + ((5 / 8) * Z3 + antiderivG (1 / 2)) := by
  have hunion : Ioi (1 : ℝ) = Ioc 1 2 ∪ Ioi 2 := by
    ext u; simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h; rcases le_or_gt u 2 with h2 | h2
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr h2
    · rintro (⟨h, _⟩ | h); exact h; linarith
  have hdisj : Disjoint (Ioc (1 : ℝ) 2) (Ioi 2) :=
    Set.disjoint_left.mpr (fun u h1 h2 => not_lt.mpr h1.2 h2)
  have hint1 : IntegrableOn swappedH (Ioc (1 : ℝ) 2) volume :=
    integrableOn_swappedH.mono_set (fun u hu => hu.1)
  have hint2 : IntegrableOn swappedH (Ioi (2 : ℝ)) volume :=
    integrableOn_swappedH.mono_set (fun u hu => lt_trans (by norm_num : (1 : ℝ) < 2) hu)
  rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
  have heq1 : ∫ u in Ioc (1 : ℝ) 2, swappedH u =
      ∫ u in Ioc (1 : ℝ) 2, Real.log u * (Real.log (u + 1) - Real.log u) / u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun u hu => by simp [swappedH, hu.2])
  have heq2 : ∫ u in Ioi (2 : ℝ), swappedH u =
      ∫ u in Ioi (2 : ℝ), (Real.log u - Real.log (u - 1)) * (Real.log (u + 1) - Real.log u) / u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (fun u hu => by simp [swappedH, not_le.mpr (show (2 : ℝ) < u from hu)])
  rw [heq1, heq2, integral_part1, integral_part2]

private lemma tripleIntegral_eval :
    OMA.S_arxiv_2004_06232.tripleIntegral = (5 / 24) * Z3 := by
  rw [OMA.S_arxiv_2004_06232.tripleIntegral]
  have hstep1 : (∫ x in Ioi (1 : ℝ), ∫ y in (0 : ℝ)..1, ∫ z in (0 : ℝ)..1,
      1 / (x * (x + y) * (x + y + z))) =
      ∫ x in Ioi (1 : ℝ), ∫ u in Ioi (1 : ℝ), kernelK x u :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => triple_inner_yz hx)
  rw [hstep1]
  set μ := volume.restrict (Ioi (1 : ℝ))
  have hmeasK : Measurable (Function.uncurry kernelK) := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    · exact (((measurable_snd.add measurable_const).log.sub measurable_snd.log).div
        (measurable_fst.mul measurable_snd))
  have hint_prod : Integrable (Function.uncurry kernelK) (μ.prod μ) := by
    rw [MeasureTheory.integrable_prod_iff' hmeasK.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := hu
      have hmeas_x : Measurable (fun x : ℝ => kernelK x u) :=
        hmeasK.comp (measurable_id.prodMk measurable_const)
      refine Integrable.mono' (g := (Ioc (1 : ℝ) u).indicator (fun _ =>
          (Real.log (u + 1) - Real.log u) / u)) ?_ hmeas_x.aestronglyMeasurable ?_
      · exact ((integrable_indicator_iff measurableSet_Ioc).mpr
          (integrableOn_const (hs := measure_Ioc_lt_top.ne))).mono_measure Measure.restrict_le_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := hx
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (kernelK_nonneg hx1 hu1)]
        dsimp [kernelK, Set.indicator]
        split_ifs with h1 h2
        · have hlog : 0 ≤ Real.log (u + 1) - Real.log u :=
            sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg hlog (by linarith : (0 : ℝ) ≤ u)]
        · exact False.elim (h2 ⟨hx1, h1.1.le⟩)
        · have hlog : 0 ≤ Real.log (u + 1) - Real.log u :=
            sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))
          positivity
        · exact le_rfl
    · refine integrableOn_swappedH.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      dsimp only [Function.uncurry]
      have hnorm : (∫ x, ‖kernelK x u‖ ∂μ) = ∫ x, kernelK x u ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (kernelK_nonneg hx hu)]
      rw [hnorm, integral_kernelK_x hu]
  have hswap := MeasureTheory.integral_integral_swap hint_prod
  change (∫ x, ∫ u, kernelK x u ∂μ ∂μ) = (5 / 24) * Z3
  rw [hswap]
  have hcongr : (∫ u, ∫ x, kernelK x u ∂μ ∂μ) = ∫ u in Ioi (1 : ℝ), swappedH u := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact integral_kernelK_x hu
  rw [hcongr, integral_swappedH]
  have hH := antiderivH_half_sub
  dsimp [antiderivH] at hH
  have hl12 : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  rw [hl12] at hH
  have hLi3m1 := Li3_neg_one
  linarith [hH, hLi3m1]

end OMA.Arxiv200406232Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_06232.main := by
  rw [OMA.Arxiv200406232Proof.riemannZeta_three_re]
  exact ⟨OMA.Arxiv200406232Proof.tripleIntegral_eval, OMA.Arxiv200406232Proof.doubleSum_eval⟩
