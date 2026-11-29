import OMAStatements.S_oeis_a380049

namespace Proof_S_oeis_a380049

open ArithmeticFunction Finset Filter MeasureTheory Asymptotics Complex
open scoped Topology

open Set (Ioi Ioc Ici Ioo)

noncomputable section

private def lio (n : ℕ) : ℂ := liouville n

private lemma lio_zero : lio 0 = 0 := by simp [lio]

private lemma lio_one : lio 1 = 1 := by simp [lio, liouville_apply_one]

private lemma lio_norm_le (n : ℕ) : ‖lio n‖ ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lio_zero]
  · simp [lio, liouville_apply hn, norm_pow]

private def lioTerm (s : ℂ) (_hs : s ≠ 0) : ℕ →*₀ ℂ where
  toFun n := lio n * (n : ℂ) ^ (-s)
  map_zero' := by simp [lio_zero]
  map_one' := by simp [lio_one]
  map_mul' n m := by
    change lio (n * m) * ((n * m : ℕ) : ℂ) ^ (-s) =
      lio n * (n : ℂ) ^ (-s) * (lio m * (m : ℂ) ^ (-s))
    rw [show lio (n * m) = lio n * lio m by simp [lio, liouville_apply_mul],
      Nat.cast_mul, natCast_mul_natCast_cpow]
    ring

private lemma lioTerm_sum (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖lioTerm s (ne_zero_of_one_lt_re hs) n‖) := by
  refine (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  change ‖lio n * (n : ℂ) ^ (-s)‖ ≤ ‖(n : ℂ) ^ (-s)‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (lio_norm_le _)

private lemma lio_term_eq (s : ℂ) (hs : 1 < s.re) (n : ℕ) :
    lioTerm s (ne_zero_of_one_lt_re hs) n = LSeries.term lio s n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [lioTerm, LSeries.term_of_ne_zero hn, cpow_neg, div_eq_mul_inv]

/-- The Liouville series and the zeta series multiply to the series supported on squares. -/
private lemma lio_zeta (s : ℂ) (hs : 1 < s.re) :
    LSeries lio s * riemannZeta s = riemannZeta (2 * s) := by
  have htwo : 1 < (2 * s).re := by simp; linarith
  have hp := (EulerProduct.eulerProduct_completely_multiplicative_hasProd (lioTerm_sum s hs)).mul
    (riemannZeta_eulerProduct_hasProd hs)
  simp_rw [lio_term_eq s hs] at hp
  change HasProd _ (LSeries lio s * riemannZeta s) at hp
  apply hp.unique
  convert riemannZeta_eulerProduct_hasProd htwo using 1
  ext p
  have hneg : lio p = -1 := by
    simp [lio, liouville_apply p.prop.ne_zero, cardFactors_apply_prime p.prop]
  have hpow : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
    rw [show -(2 * s) = -s + -s by ring, cpow_add _ _ (by exact_mod_cast p.prop.ne_zero), pow_two]
  rw [← lio_term_eq s hs]
  change (1 - lio p * (p : ℂ) ^ (-s))⁻¹ * (1 - (p : ℂ) ^ (-s))⁻¹ =
    (1 - (p : ℂ) ^ (-(2 * s)))⁻¹
  rw [hneg, hpow, ← mul_inv]
  congr 1
  ring

private def tent (n : ℕ) (x : ℝ) : ℂ := lio n * (max (x - n) 0 : ℝ)

/-- The order-one Riesz sum of the Liouville coefficients, evaluated at a real argument. -/
private def riesz (x : ℝ) : ℂ := ∑ n ∈ range (⌊x⌋₊ + 1), tent n x

private lemma tent_zero {x : ℝ} {n : ℕ} (h : x ≤ n) : tent n x = 0 := by
  simp [tent, max_eq_right (sub_nonpos.mpr h)]

private lemma riesz_eq_sum {x : ℝ} {N : ℕ} (h : x < N + 1) :
    riesz x = ∑ n ∈ range (N + 1), tent n x := by
  by_cases hx : 0 ≤ x
  · have hf : ⌊x⌋₊ ≤ N := by
      have := Nat.floor_le hx
      by_contra! hn
      have hc : (N : ℝ) + 1 ≤ ⌊x⌋₊ := by exact_mod_cast hn
      linarith
    unfold riesz
    exact Finset.sum_subset (f := fun n ↦ tent n x) (range_mono (Nat.succ_le_succ hf)) fun n hn hmem ↦
      tent_zero (by
        rw [mem_range, not_lt] at hmem
        exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hmem))
  · have hl (n : ℕ) : tent n x = 0 := tent_zero (by linarith [Nat.cast_nonneg (α := ℝ) n])
    simp [riesz, hl]

private lemma continuous_riesz : Continuous riesz := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt x
  have hcont : Continuous (fun y : ℝ ↦ ∑ n ∈ range (N + 1), tent n y) :=
    continuous_finsetSum _ fun n _ ↦ by unfold tent; fun_prop
  refine hcont.continuousAt.congr ?_
  filter_upwards [gt_mem_nhds (show x < (N : ℝ) + 1 by linarith)] with y hy
  exact (riesz_eq_sum hy).symm

private lemma riesz_zero {x : ℝ} (hx : x < 1) : riesz x = 0 := by
  rw [riesz_eq_sum (N := 0) (by simpa using hx)]
  simp [tent, lio_zero]

private lemma A_eq_sum (n : ℕ) :
    (OMA.S_oeis_a380049.A072203 n : ℂ) = -∑ j ∈ Icc 2 n, lio j := by
  classical
  rw [OMA.S_oeis_a380049.A072203, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
  rcases Nat.even_or_odd (cardFactors j) with he | ho
  · rw [if_neg (Nat.not_odd_iff_even.mpr he), if_pos he]
    simp [lio, liouville_apply hj0, he.neg_one_pow]
  · rw [if_pos ho, if_neg (Nat.not_even_iff_odd.mpr ho)]
    simp [lio, liouville_apply hj0, ho.neg_one_pow]

/-- Excluding 1 in the sequence contributes the linear term in this identity. -/
private lemma riesz_succ (n : ℕ) :
    riesz ((n : ℝ) + 1) = n - (OMA.S_oeis_a380049.a n : ℂ) := by
  rw [riesz_eq_sum (N := n + 1) (by push_cast; linarith), sum_range_succ]
  have hzero : tent (n + 1) ((n : ℝ) + 1) = 0 := tent_zero (by simp)
  rw [hzero, add_zero, Nat.range_succ_eq_Icc_zero,
    ← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by simp)]
  simp only [tent, lio_zero, zero_mul, zero_add]
  have hn (j : ℕ) (hj : j ∈ Icc 1 n) :
      (max ((n : ℝ) + 1 - j) 0 : ℝ) = (n + 1 - j : ℕ) := by
    rw [Nat.cast_sub (by have := (mem_Icc.mp hj).2; omega)]
    push_cast
    rw [max_eq_left]
    have hh : (j : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hj).2
    linarith
  simp_rw [OMA.S_oeis_a380049.a, Int.cast_sum, A_eq_sum, sum_neg_distrib, sub_neg_eq_add]
  have hswap :
      (∑ k ∈ Icc 1 n, ∑ j ∈ Icc 2 k, lio j) =
        ∑ j ∈ Icc 2 n, lio j * (n + 1 - j : ℕ) := by
    calc
      _ = ∑ k ∈ Icc 1 n, ∑ j ∈ Icc 2 n with j ≤ k, lio j := by
        refine sum_congr rfl fun k hk ↦ ?_
        congr 1
        ext j
        have := (mem_Icc.mp hk).2
        simp only [mem_Icc, mem_filter]
        omega
      _ = ∑ j ∈ Icc 2 n, ∑ k ∈ Icc 1 n with j ≤ k, lio j := sum_comm' (by aesop)
      _ = _ := by
        refine sum_congr rfl fun j hj ↦ ?_
        have heq : (Icc 1 n).filter (fun k ↦ j ≤ k) = Icc j n := by
          ext k
          have := (mem_Icc.mp hj).1
          simp only [mem_filter, mem_Icc]
          omega
        rw [heq, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_comm]
  rw [hswap]
  rcases n with _ | n
  · simp
  · rw [← insert_Icc_add_one_left_eq_Icc (show 1 ≤ n + 1 by omega), sum_insert (by simp)]
    have h1 := hn 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [lio_one, one_mul, h1, ofReal_natCast, Nat.add_sub_cancel]
    apply congrArg (fun y : ℂ ↦ (↑(n + 1) : ℂ) + y)
    exact sum_congr rfl fun j hj ↦ by
      rw [hn j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩),
        ofReal_natCast]

private lemma riesz_close {x : ℝ} (hx : 1 ≤ x) :
    ‖riesz x - riesz ((⌊x⌋₊ : ℝ) + 1)‖ ≤ 2 * x := by
  let n := ⌊x⌋₊
  have hn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnx : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  change ‖riesz x - riesz ((n : ℝ) + 1)‖ ≤ _
  rw [riesz_eq_sum hnx, riesz_eq_sum (N := n + 1) (by push_cast; linarith),
    sum_range_succ (n := n + 1), tent_zero (n := n + 1) (by simp), add_zero, ← sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ range (n + 1), ‖tent j x - tent j ((n : ℝ) + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (n + 1), (1 : ℝ) := by
      apply sum_le_sum
      intro j hj
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
      rw [tent, tent, ← mul_sub, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs,
        max_eq_left (by linarith), max_eq_left (by linarith)]
      refine mul_le_one₀ (lio_norm_le j) (abs_nonneg _) ?_
      rw [abs_le]
      constructor <;> linarith
    _ ≤ _ := by simp; linarith

private lemma real_linear_small :
    (fun x : ℝ ↦ x) =o[atTop] (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) := by
  apply Asymptotics.isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact fun hh ↦ ((Real.rpow_pos_of_pos hx _).ne' hh).elim
  · refine (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [show (-(1 / 2) : ℝ) = 1 - 3 / 2 by norm_num, Real.rpow_sub hx, Real.rpow_one]

private lemma nat_linear_small :
    Tendsto (fun n : ℕ ↦ (n : ℂ) / (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 0) := by
  have hl := real_linear_small.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using (tendsto_ofReal_iff.mpr hl)

private lemma riesz_limit {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (OMA.S_oeis_a380049.a n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (-(c : ℂ))) := by
  have ha : Tendsto (fun n : ℕ ↦ (OMA.S_oeis_a380049.a n : ℂ) /
      (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (c : ℂ)) := by
    apply tendsto_ofReal_iff.mpr at h
    simpa using h
  have hn : Tendsto (fun n : ℕ ↦ riesz ((n : ℝ) + 1) /
      (((n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (-(c : ℂ))) := by
    simpa only [riesz_succ, sub_div, zero_sub] using nat_linear_small.sub ha
  have hratio : Tendsto (fun x : ℝ ↦ ((((⌊x⌋₊ : ℝ) / x) ^ (3 / 2 : ℝ) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    have hpow : ContinuousAt (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) 1 :=
      Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)
    simpa only [Function.comp_def, Real.one_rpow, ofReal_one] using
      (continuous_ofReal.continuousAt.tendsto.comp (hpow.tendsto.comp tendsto_nat_floor_div_atTop))
  have hfloor : Tendsto (fun x : ℝ ↦ riesz ((⌊x⌋₊ : ℝ) + 1) /
      ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 (-(c : ℂ))) := by
    have hh := (hn.comp tendsto_nat_floor_atTop).mul hratio
    rw [mul_one] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx' : 0 < x := by linarith
    have hfloor' : 0 < (⌊x⌋₊ : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((Nat.le_floor_iff hx'.le).mpr (by simpa using hx))
    simp only [Function.comp_apply]
    rw [Real.div_rpow (by positivity) hx'.le, ofReal_div, div_mul_div_cancel₀]
    exact ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hfloor' _).ne'
  have hsmall : (fun x : ℝ ↦ riesz x - riesz ((⌊x⌋₊ : ℝ) + 1)) =o[atTop]
      (fun x : ℝ ↦ ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) := by
    apply (IsBigO.trans_isLittleO (g := fun x : ℝ ↦ x))
    · apply IsBigO.of_bound 2
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simpa [Real.norm_of_nonneg (by linarith : 0 ≤ x)] using riesz_close hx
    · rw [← isLittleO_norm_right]
      apply real_linear_small.congr' EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp [abs_of_nonneg (Real.rpow_nonneg hx _)]
  have hh := hsmall.tendsto_div_nhds_zero.add hfloor
  simpa only [sub_div, sub_add_cancel, zero_add] using hh

private def kernel (s : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-s - 2)

private def transform (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), kernel s x * riesz x

private lemma transform_eq_mellin (s : ℂ) : transform s = mellin riesz (-s - 1) := by
  have he : -s - 1 - 1 = -s - 2 := by ring
  rw [transform, mellin, he]
  simp only [kernel, smul_eq_mul]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Set.Ioi_subset_Ioi (by norm_num))
  intro x hx
  have hx' : x ≤ 1 := by simpa using hx.2
  rcases eq_or_lt_of_le hx' with rfl | hlt
  · have h1 : riesz 1 = 0 := by simpa [OMA.S_oeis_a380049.a] using riesz_succ 0
    simp [h1]
  · simp [riesz_zero hlt]

private lemma kernelNorm {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖kernel s x‖ = x ^ (-s.re - 2) := by
  rw [kernel, norm_cpow_eq_rpow_re_of_pos hx]
  simp

private lemma tent_kernel_integral (s : ℂ) (hs : 1 < s.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ kernel s x * tent n x) (Ioi 1) ∧
    (∫ x in Ioi (1 : ℝ), kernel s x * tent n x) =
      LSeries.term lio s n / (s * (s + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tent, lio_zero]
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsub : Ioi (n : ℝ) ⊆ Ioi 1 :=
    Set.Ioi_subset_Ioi (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  have hp : (-s - 1).re < -1 := by simp; linarith
  have hq : (-s - 2).re < -1 := by simp; linarith
  have hzero : ∀ x ∈ Ioi (1 : ℝ) \ Ioi (n : ℝ), kernel s x * tent n x = 0 := by
    intro x hx
    rw [tent_zero (by simpa using hx.2), mul_zero]
  have he : Set.EqOn (fun x : ℝ ↦ kernel s x * tent n x)
      (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) * lio n -
        (x : ℂ) ^ (-s - 2) * (lio n * n)) (Ioi (n : ℝ)) := by
    intro x hx
    have hx0 : 0 < x := hnR.trans hx
    have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx0.ne'
    have hxp : (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s - 2) * x := by
      rw [show -s - 1 = (-s - 2) + 1 by ring, cpow_add _ _ hxC, cpow_one]
    change kernel s x * tent n x = (x : ℂ) ^ (-s - 1) * lio n -
        (x : ℂ) ^ (-s - 2) * (lio n * n)
    rw [kernel, tent, max_eq_left (sub_nonneg.mpr hx.le), ofReal_sub, ofReal_natCast, hxp]
    ring
  have hint : IntegrableOn (fun x : ℝ ↦ kernel s x * tent n x) (Ioi (n : ℝ)) :=
    IntegrableOn.congr_fun
      (((integrableOn_Ioi_cpow_of_lt hp hnR).mul_const (lio n)).sub
        ((integrableOn_Ioi_cpow_of_lt hq hnR).mul_const (lio n * n))) he.symm measurableSet_Ioi
  constructor
  · rw [← Set.union_sdiff_cancel hsub, integrableOn_union]
    exact ⟨hint, IntegrableOn.congr_fun (integrableOn_zero (μ := volume))
      (fun x hx ↦ (hzero x hx).symm) (measurableSet_Ioi.diff measurableSet_Ioi)⟩
  · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub hzero]
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_sub, integral_mul_const,
      integral_mul_const, integral_Ioi_cpow_of_lt hp hnR, integral_Ioi_cpow_of_lt hq hnR]
    · simp only [ofReal_natCast]
      rw [show -s - 1 + 1 = -s by ring, show -s - 2 + 1 = -s - 1 by ring]
      have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [show -s - 1 = -s - (1 : ℂ) by rfl, cpow_sub _ _ hnC, cpow_one,
        LSeries.term_of_ne_zero hn, cpow_neg]
      have hs0 : s ≠ 0 := ne_zero_of_one_lt_re hs
      have hs1 : s + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
      have hnP : (n : ℂ) ^ s ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hnC)
      rw [show -s - 1 = -(s + 1) by ring]
      field_simp [hs0, hs1, hnC, hnP]
      ring
    · exact (integrableOn_Ioi_cpow_of_lt hp hnR).mul_const _
    · exact (integrableOn_Ioi_cpow_of_lt hq hnR).mul_const _

private lemma tent_kernel_norm_bound (s : ℂ) (hs : 1 < s.re) (n : ℕ) :
    (∫ x in Ioi (1 : ℝ), ‖kernel s x * tent n x‖) ≤
      ‖riemannZetaSummandHom (ne_zero_of_one_lt_re hs) n‖ / s.re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tent, lio_zero, _root_.map_zero]
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsub : Ioi (n : ℝ) ⊆ Ioi 1 :=
    Set.Ioi_subset_Ioi (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
    (fun x hx ↦ by rw [tent_zero (by simpa using hx.2), mul_zero, norm_zero])]
  calc
    _ ≤ ∫ x in Ioi (n : ℝ), x ^ (-s.re - 1) := by
      refine setIntegral_mono_on ((tent_kernel_integral s hs n).1.mono_set hsub).norm
        (integrableOn_Ioi_rpow_of_lt (by linarith) hnR) measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := hnR.trans hx
      rw [norm_mul, kernelNorm hx0, tent, norm_mul, norm_real, Real.norm_of_nonneg (le_max_right _ _)]
      calc
        _ ≤ x ^ (-s.re - 2) * (1 * x) := by
          gcongr
          · exact lio_norm_le _
          · exact max_le (by linarith) hx0.le
        _ = _ := by
          rw [one_mul]
          conv => lhs; rhs; rw [← Real.rpow_one x]
          rw [← Real.rpow_add hx0]
          congr 1
          ring
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith) hnR]
      change -((n : ℝ) ^ (-s.re - 1 + 1)) / (-s.re - 1 + 1) = ‖(n : ℂ) ^ (-s)‖ / s.re
      rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
      simp

private lemma transform_eq (s : ℂ) (hs : 1 < s.re) :
    transform s = LSeries lio s / (s * (s + 1)) := by
  have ht : ∀ x : ℝ, kernel s x * riesz x = ∑' n, kernel s x * tent n x := by
    intro x
    rw [riesz, Finset.mul_sum]
    symm
    refine tsum_eq_sum (s := range (⌊x⌋₊ + 1)) fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    rw [tent_zero ((Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hn)), mul_zero]
  rw [transform]
  simp_rw [ht]
  rw [← integral_tsum_of_summable_integral_norm (fun n ↦ (tent_kernel_integral s hs n).1)]
  · simp_rw [(tent_kernel_integral s hs _).2]
    rw [tsum_div_const]
    rfl
  · exact ((summable_riemannZetaSummand hs).div_const s.re).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (tent_kernel_norm_bound s hs)

private def xi (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma xi_diff : Differentiable ℂ xi := by
  have hpoly : Differentiable ℂ (fun s : ℂ ↦ s * (s - 1)) := by fun_prop
  exact (hpoly.mul differentiable_completedZeta₀).add_const 1

private lemma xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  simp only [xi, completedRiemannZeta₀_one_sub]
  ring

private lemma xi_mul_zeta {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    xi s * (Gammaℝ s)⁻¹ = s * (s - 1) * riemannZeta s := by
  have hn : s ≠ 0 := ne_zero_of_re_pos hs
  rw [riemannZeta_def_of_ne_zero hn, completedRiemannZeta_eq, xi]
  have hn1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn2 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [div_eq_mul_inv _ (Gammaℝ s), ← mul_assoc]
  congr 1
  field_simp [hn, hn1, hn2]
  ring

private lemma xi_ne_zero_re_ge_one {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · simp [xi]
  intro hz
  have he := xi_mul_zeta (zero_lt_one.trans_le hs) h1
  rw [hz, zero_mul] at he
  exact (mul_ne_zero (mul_ne_zero (ne_zero_of_re_pos (zero_lt_one.trans_le hs))
    (sub_ne_zero.mpr h1)) (riemannZeta_ne_zero_of_one_le_re hs)) he.symm

private lemma transform_diff {c : ℂ}
    (h : Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 c))
    {s : ℂ} (hs : 1 / 2 < s.re) : DifferentiableAt ℂ transform s := by
  have hO : riesz =O[atTop] (fun x : ℝ ↦ x ^ (3 / 2 : ℝ)) := by
    refine isBigO_ofReal_right.mp (isBigO_of_div_tendsto_nhds ?_ c h)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact fun hzero ↦ False.elim ((ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hx _).ne') hzero)
  let b : ℝ := (-s - 1).re - 1
  have hbot : riesz =O[𝓝[>] (0 : ℝ)] (fun x ↦ x ^ (-b)) := by
    apply IsBigO.of_bound 0
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simp [riesz_zero hx.2]
  have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s - 1)
    (a := -(3 / 2)) (b := b) (continuous_riesz.continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (by simpa using hO) (by simp; linarith) hbot (by dsimp [b]; linarith)
  have he : transform = fun z : ℂ ↦ mellin riesz (-z - 1) := funext transform_eq_mellin
  rw [he]
  have hg : DifferentiableAt ℂ (fun z : ℂ ↦ -z - 1) s := by fun_prop
  exact DifferentiableAt.comp (g := mellin riesz) (f := fun z : ℂ ↦ -z - 1) s hd hg

private def regular (s : ℂ) : ℂ := xi s * (Gammaℝ s)⁻¹

private lemma regular_diff : Differentiable ℂ regular :=
  xi_diff.mul differentiable_Gammaℝ_inv

/-- The Mellin identity continues across the half-plane of convergence after clearing the pole. -/
private lemma transform_identity {c : ℂ}
    (h : Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 c))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    transform s * (s * (s + 1)) * regular s * (2 * s * (2 * s - 1)) =
      regular (2 * s) * (s * (s - 1)) := by
  let U := {s : ℂ | 1 / 2 < s.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage _ isOpen_Ioi
  let F : ℂ → ℂ := fun s ↦ transform s * (s * (s + 1)) * regular s * (2 * s * (2 * s - 1))
  let G : ℂ → ℂ := fun s ↦ regular (2 * s) * (s * (s - 1))
  have ht : DifferentiableOn ℂ transform U :=
    fun s hs ↦ (transform_diff h hs).differentiableWithinAt
  have hP1 : Differentiable ℂ (fun s : ℂ ↦ s * (s + 1)) := by fun_prop
  have hP2 : Differentiable ℂ (fun s : ℂ ↦ 2 * s * (2 * s - 1)) := by fun_prop
  have hF : DifferentiableOn ℂ F U :=
    ((ht.mul hP1.differentiableOn).mul regular_diff.differentiableOn).mul hP2.differentiableOn
  have hP3 : Differentiable ℂ (fun s : ℂ ↦ s * (s - 1)) := by fun_prop
  have hG : Differentiable ℂ G :=
    (regular_diff.comp (show Differentiable ℂ (fun s : ℂ ↦ 2 * s) by fun_prop)).mul hP3
  have he (z : ℂ) (hz : 1 < z.re) : F z = G z := by
    have h2 : 1 < (2 * z).re := by simp; linarith
    have h1 : z ≠ 1 := by intro e; simp [e] at hz
    have h21 : 2 * z ≠ 1 := by intro e; simp [e] at h2
    have h0 : z * (z + 1) ≠ 0 := mul_ne_zero (ne_zero_of_one_lt_re hz)
      (ne_zero_of_re_pos (by simp; linarith))
    dsimp [F, G, regular]
    rw [transform_eq z hz, div_mul_cancel₀ _ h0, xi_mul_zeta (zero_lt_one.trans hz) h1,
      xi_mul_zeta (zero_lt_one.trans h2) h21]
    calc
      _ = (LSeries lio z * riemannZeta z) * (z * (z - 1)) * (2 * z * (2 * z - 1)) := by ring
      _ = _ := by rw [lio_zeta z hz]; ring
  apply (hF.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hG.differentiableOn.analyticOnNhd ho) (convex_halfSpace_re_gt _).isPreconnected
    (z₀ := (2 : ℂ)) (by norm_num [U]) ?_ hs
  have hevent : ∀ᶠ z : ℂ in 𝓝 2, 1 < z.re :=
    continuous_re.continuousAt.tendsto.eventually (lt_mem_nhds (by norm_num))
  exact hevent.mono he

private def remainder (c : ℂ) (x : ℝ) : ℂ := riesz x - c * (x ^ (3 / 2 : ℝ) : ℝ)

private def remainderTransform (c : ℂ) (s : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), kernel s x * remainder c x

private lemma remainder_bound {c : ℂ}
    (h : Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ 0, ∀ x : ℝ, 1 < x →
      ‖remainder c x‖ ≤ (ε + K / x) * x ^ (3 / 2 : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ ‖riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) - c‖
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h ε hε)
  let U := max T 1
  have hU : 1 ≤ U := le_max_right _ _
  have hg : ContinuousOn g (Set.Icc 1 U) := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx.1
    apply ContinuousAt.continuousWithinAt
    have hp := (Real.continuousAt_rpow_const x (3 / 2) (Or.inl hx0.ne')).ofReal
    exact ((continuous_riesz.continuousAt.div hp (ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos hx0 _).ne')).sub continuousAt_const).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  refine ⟨max M 0 * U, mul_nonneg (le_max_right _ _) (zero_le_one.trans hU), ?_⟩
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hgx : g x ≤ ε + (max M 0 * U) / x := by
    by_cases hxu : x ≤ U
    · have hm : g x ≤ M := hM ⟨x, ⟨hx.le, hxu⟩, rfl⟩
      have hb : max M 0 ≤ (max M 0 * U) / x := (le_div_iff₀ hx0).2
        (mul_le_mul_of_nonneg_left hxu (le_max_right _ _))
      linarith [le_max_left M 0]
    · have he := hT x ((le_max_left T 1).trans (le_of_not_ge hxu))
      change dist _ c < ε at he
      rw [dist_eq_norm] at he
      have hh : 0 ≤ (max M 0 * U) / x := by positivity
      change g x < ε at he
      linarith
  have hnorm : g x = ‖remainder c x‖ / x ^ (3 / 2 : ℝ) := by
    dsimp [g, remainder]
    rw [div_sub' (ofReal_ne_zero.mpr hp.ne'), norm_div, norm_real, Real.norm_of_nonneg hp.le, mul_comm c]
  rw [hnorm, div_le_iff₀ hp] at hgx
  exact hgx

private lemma weighted_remainder {c : ℂ} {s : ℂ} {ε K : ℝ}
    (hs : 1 / 2 < s.re) (_hε : 0 ≤ ε) (_hK : 0 ≤ K)
    (hB : ∀ x : ℝ, 1 < x → ‖remainder c x‖ ≤ (ε + K / x) * x ^ (3 / 2 : ℝ)) :
    IntegrableOn (fun x ↦ kernel s x * remainder c x) (Ioi (1 : ℝ)) ∧
      ‖remainderTransform c s‖ ≤ ε / (s.re - 1 / 2) + K / (s.re + 1 / 2) := by
  let v : ℝ → ℝ := fun x ↦ ε * x ^ (-s.re - 1 / 2) + K * x ^ (-s.re - 3 / 2)
  have hI1 := integrableOn_Ioi_rpow_of_lt (a := -s.re - 1 / 2) (by linarith) (c := 1) zero_lt_one
  have hI2 := integrableOn_Ioi_rpow_of_lt (a := -s.re - 3 / 2) (by linarith) (c := 1) zero_lt_one
  have hI : IntegrableOn v (Ioi (1 : ℝ)) := (hI1.const_mul _).add (hI2.const_mul _)
  have hdom : ∀ x ∈ Ioi (1 : ℝ), ‖kernel s x * remainder c x‖ ≤ v x := by
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, kernelNorm hx0]
    refine (mul_le_mul_of_nonneg_left (hB x hx) (Real.rpow_nonneg hx0.le _)).trans_eq ?_
    dsimp [v]
    rw [mul_left_comm, add_mul]
    have h1 : x ^ (-s.re - 2) * x ^ (3 / 2 : ℝ) = x ^ (-s.re - 1 / 2) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : x ^ (-s.re - 1 / 2) / x = x ^ (-s.re - 3 / 2) := by
      conv => lhs; rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx0]
      congr 1
      ring
    rw [h1]
    congr 1
    rw [← h2]
    ring
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ kernel s x * remainder c x)
      (volume.restrict (Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    apply ContinuousAt.continuousWithinAt
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inr hx0.ne')).mul
      (continuous_riesz.continuousAt.sub (continuousAt_const.mul
        (Real.continuousAt_rpow_const x _ (Or.inl hx0.ne')).ofReal))
  have hInt : IntegrableOn (fun x ↦ kernel s x * remainder c x) (Ioi (1 : ℝ)) :=
    hI.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono hdom)
  refine ⟨hInt, (norm_integral_le_integral_norm _).trans ?_⟩
  calc
    _ ≤ ∫ x in Ioi (1 : ℝ), v x :=
      setIntegral_mono_on hInt.norm hI measurableSet_Ioi hdom
    _ = _ := by
      dsimp [v]
      rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
        integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
        integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow, Real.one_rpow]
      rw [show -s.re - 1 / 2 + 1 = -(s.re - 1 / 2) by ring,
        show -s.re - 3 / 2 + 1 = -(s.re + 1 / 2) by ring]
      simp only [div_eq_mul_inv, inv_neg, mul_neg, neg_mul, neg_neg, one_mul]

private lemma transform_split {c : ℂ}
    (h : Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 c))
    {s : ℂ} (hs : 1 / 2 < s.re) :
    transform s = remainderTransform c s + c / (s - 1 / 2) := by
  obtain ⟨K, hK, hb⟩ := remainder_bound h zero_lt_one
  have hi := (weighted_remainder hs zero_le_one hK hb).1
  have hs' : (-s - 1 / 2).re < -1 := by simp; linarith
  have hmod := (integrableOn_Ioi_cpow_of_lt hs' (c := 1) zero_lt_one).const_mul c
  rw [transform, remainderTransform]
  calc
    _ = ∫ x in Ioi (1 : ℝ), (kernel s x * remainder c x + c * (x : ℂ) ^ (-s - 1 / 2)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := zero_lt_one.trans hx
      have he : (x : ℂ) ^ (-s - 1 / 2) = kernel s x * ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [kernel, ofReal_cpow hx0.le, ofReal_div, ofReal_ofNat, ofReal_ofNat,
          ← cpow_add _ _ (ofReal_ne_zero.mpr hx0.ne')]
        congr 1
        ring
      rw [he, remainder]
      ring
    _ = _ := by
      rw [integral_add hi hmod, integral_const_mul, integral_Ioi_cpow_of_lt hs' zero_lt_one,
        ofReal_one, one_cpow, show -s - 1 / 2 + 1 = -(s - 1 / 2) by ring]
      simp only [div_eq_mul_inv, inv_neg, mul_neg, neg_mul, neg_neg, one_mul]

private lemma scaled_remainder_tendsto {c : ℂ}
    (h : Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 c))
    {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    Tendsto (fun t : ℝ ↦ (t : ℂ) * remainderTransform c (ρ + t)) (𝓝[>] 0) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨K, hK, hb⟩ := remainder_bound h (half_pos hε)
  have hlim : Tendsto (fun t : ℝ ↦ t * K / (1 + t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show ContinuousAt (fun t : ℝ ↦ t * K / (1 + t)) 0 by fun_prop (disch := norm_num)).tendsto)
  filter_upwards [eventually_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (half_pos hε))] with t ht htε
  have ht0 : 0 < t := ht
  have hs : 1 / 2 < (ρ + (t : ℂ)).re := by simp [hr]; linarith
  have hw := (weighted_remainder hs (half_pos hε).le hK hb).2
  rw [dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg ht0.le]
  calc
    _ ≤ t * ((ε / 2) / t + K / (1 + t)) := by
      apply mul_le_mul_of_nonneg_left _ ht0.le
      simpa only [add_re, ofReal_re, hr,
        show (1 / 2 : ℝ) + t - 1 / 2 = t by ring,
        show (1 / 2 : ℝ) + t + 1 / 2 = 1 + t by ring] using hw
    _ = ε / 2 + t * K / (1 + t) := by
      have ht1 : 1 + t ≠ 0 := by linarith
      field_simp [ht0.ne', ht1]
    _ < ε := by linarith

/-- A limiting normalized Riesz sum can contribute only a real pole on the boundary. -/
private lemma boundary_scaled {c : ℂ}
    (h : Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 c))
    {ρ : ℂ} (hr : ρ.re = 1 / 2) :
    Tendsto (fun t : ℝ ↦ (2 * (ρ + t) - 1) * ((t : ℂ) * transform (ρ + t)))
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun t : ℝ ↦ (2 * (ρ + t) - 1 : ℂ)) (𝓝[>] 0) (𝓝 (2 * ρ - 1)) :=
    by simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show ContinuousAt (fun t : ℝ ↦ (2 * (ρ + t) - 1 : ℂ)) 0 by fun_prop).tendsto)
  have hrem := hc.mul (scaled_remainder_tendsto h hr)
  rw [mul_zero] at hrem
  have ht : Tendsto (fun t : ℝ ↦ (2 * c * (t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (show ContinuousAt (fun t : ℝ ↦ 2 * c * (t : ℂ)) 0 by fun_prop).tendsto)
  refine (hrem.add ht).congr' ?_ |>.trans_eq (by simp)
  filter_upwards [eventually_mem_nhdsWithin] with t ht0
  have htp : 0 < t := ht0
  have hs : 1 / 2 < (ρ + (t : ℂ)).re := by simp [hr]; linarith
  have hn : ρ + (t : ℂ) - 1 / 2 ≠ 0 := ne_zero_of_re_pos (by
    rw [sub_re]; norm_num; linarith)
  have he : (2 * (ρ + (t : ℂ)) - 1) * ((t : ℂ) * (c / (ρ + t - 1 / 2))) =
      2 * c * (t : ℂ) := by
    rw [show 2 * (ρ + (t : ℂ)) - 1 = 2 * (ρ + t - 1 / 2) by ring]
    calc
      _ = 2 * c * (t : ℂ) * ((ρ + t - 1 / 2) / (ρ + t - 1 / 2)) := by ring
      _ = _ := by rw [div_self hn, mul_one]
  rw [transform_split h hs, mul_add (t : ℂ), mul_add (2 * (ρ + (t : ℂ)) - 1), he]

private lemma theta_bound :
    ∃ a > 0, ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      ‖HurwitzZeta.evenKernel 0 x - 1‖ ≤ C * Real.exp (-a * x) := by
  obtain ⟨a, ha, h⟩ := HurwitzZeta.isBigO_atTop_evenKernel_sub 0
  obtain ⟨D, hD, hd⟩ := (by simpa using h : (HurwitzZeta.evenKernel 0 · - 1) =O[atTop]
    (fun x ↦ Real.exp (-a * x))).exists_pos
  obtain ⟨T, hT⟩ := eventually_atTop.mp hd.bound
  let U := max T 1
  let f : ℝ → ℝ := fun x ↦ ‖HurwitzZeta.evenKernel 0 x - 1‖ / Real.exp (-a * x)
  have hf : ContinuousOn f (Set.Icc 1 U) := by
    unfold f
    apply ContinuousOn.div
    · exact (((HurwitzZeta.continuousOn_evenKernel 0).mono (by intro x hx; exact zero_lt_one.trans_le hx.1)).sub
        continuousOn_const).norm
    · fun_prop
    · exact fun x _ ↦ (Real.exp_pos _).ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hf).bddAbove
  let C := max D M
  refine ⟨a, ha, C, hD.trans_le (le_max_left _ _), fun x hx ↦ ?_⟩
  by_cases hxU : x ≤ U
  · have hm : f x ≤ M := hM ⟨x, ⟨hx, hxU⟩, rfl⟩
    exact (div_le_iff₀ (Real.exp_pos _)).mp (hm.trans (le_max_right _ _))
  · have hh := hT x ((le_max_left T 1).trans (le_of_not_ge hxU))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Exponential theta decay bounds the completed zeta function uniformly in the Mellin parameter. -/
private lemma theta_mellin_pointwise {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hb : ∀ x : ℝ, 1 ≤ x →
      ‖HurwitzZeta.evenKernel 0 x - 1‖ ≤ C * Real.exp (-a * x))
    (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖(x : ℂ) ^ (s / 2 - 1) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x‖ ≤
      (C * Real.exp (2 * (2 / a) ^ (1 / 2 : ℝ) * (2 + ‖s‖) ^ (3 / 2 : ℝ))) *
        Real.exp (-(a / 2) * x) := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  let r := (s / 2 - 1).re
  let u := 2 + ‖s‖
  have hu : 0 < u := by dsimp [u]; positivity
  have hrr : r = s.re / 2 - 1 := by simp [r, div_ofNat_re]
  have hrU : r ≤ u := by
    rw [hrr]
    dsimp [u]
    linarith [re_le_norm s, norm_nonneg s]
  have hrL : -r + 1 / 2 ≤ u := by
    rw [hrr]
    dsimp [u]
    linarith [neg_le_abs s.re, abs_re_le_norm s, norm_nonneg s]
  have hbound (t : ℝ) (ht : 1 ≤ t) :
      t ^ u * Real.exp (-a * t) ≤
        Real.exp (2 * (2 / a) ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ)) * Real.exp (-(a / 2) * t) := by
    let A := 2 * u / a
    have hA : 0 < A := by dsimp [A]; positivity
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 hA)
    rw [Real.log_div ht0.ne' hA.ne'] at hlog
    have he : u * (t / A) = a * t / 2 := by
      dsimp [A]; field_simp
    have hlog' : u * Real.log t ≤ u * Real.log A + a * t / 2 := by
      have hh := mul_le_mul_of_nonneg_left hlog hu.le
      rw [mul_sub, mul_sub, he] at hh
      linarith
    have hlogA : u * Real.log A ≤ 2 * (2 / a) ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ) := by
      refine (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hA.le (by norm_num : 0 < (1 / 2 : ℝ))) hu.le).trans_eq ?_
      rw [show A = (2 / a) * u by dsimp [A]; ring, Real.mul_rpow (by positivity) hu.le]
      have hh : u * u ^ (1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) := by
        rw [show u * u ^ (1 / 2 : ℝ) = u ^ (1 : ℝ) * u ^ (1 / 2 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hu]
        norm_num
      rw [show u * ((2 / a) ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ) / (1 / 2)) =
        2 * (2 / a) ^ (1 / 2 : ℝ) * (u * u ^ (1 / 2 : ℝ)) by ring, hh]
    rw [Real.rpow_def_of_pos ht0, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  change ‖(x : ℂ) ^ (s / 2 - 1) • P.f_modif x‖ ≤ _
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hx]
  have hlarge {t : ℝ} (ht : 1 < t) :
      ‖P.f_modif t‖ ≤ C * Real.exp (-a * t) := by
    have he : P.f_modif t = (↑(HurwitzZeta.evenKernel 0 t - 1) : ℂ) := by
      simp [P, WeakFEPair.f_modif, HurwitzZeta.hurwitzEvenFEPair, ht, not_lt.mpr ht.le]
    rw [he, norm_real]
    exact hb t ht.le
  have combine (t : ℝ) (ht : 1 ≤ t) (hxt : x ≤ t) :
      t ^ u * (C * Real.exp (-a * t)) ≤
        (C * Real.exp (2 * (2 / a) ^ (1 / 2 : ℝ) * u ^ (3 / 2 : ℝ))) *
          Real.exp (-(a / 2) * x) := by
    rw [mul_left_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC.le
    exact (hbound t ht).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le)
  rcases lt_trichotomy x 1 with hx1 | rfl | hx1
  · let t := 1 / x
    have ht : 1 < t := (one_lt_div hx).mpr hx1
    have hxt : x ≤ t := hx1.le.trans ht.le
    have hfe := P.hf_modif_FE t (zero_lt_one.trans ht)
    have hfe' : P.f_modif x = ((t ^ (1 / 2 : ℝ) : ℝ) : ℂ) • P.f_modif t := by
      have hEq : 1 / t = x := by simp [t]
      change P.f_modif (1 / t) = (P.ε * ↑(t ^ P.k)) • P.symm.f_modif t at hfe
      rw [show P.symm = P from HurwitzZeta.hurwitzEvenFEPair_zero_symm, hEq] at hfe
      simpa [P, HurwitzZeta.hurwitzEvenFEPair] using hfe
    rw [hfe', norm_smul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht.le) _)]
    have he : x ^ r * t ^ (1 / 2 : ℝ) = t ^ (-r + 1 / 2) := by
      rw [Real.rpow_add (zero_lt_one.trans ht)]
      have htx : t ^ (-r) = x ^ r := by
        dsimp [t]
        rw [one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
      rw [htx]
    rw [← mul_assoc, he]
    refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le ht.le hrL) (hlarge ht)
      (norm_nonneg _) (Real.rpow_nonneg (zero_le_one.trans ht.le) _)).trans (combine t ht.le hxt)
  · simp [P, WeakFEPair.f_modif]
    positivity
  · refine (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hx1.le hrU) (hlarge hx1)
      (norm_nonneg _) (Real.rpow_nonneg hx.le _)).trans (combine x hx1.le le_rfl)

private lemma completed_growth :
    ∃ K > 0, ∃ D > 0, ∀ s : ℂ, ‖completedRiemannZeta₀ s‖ ≤
      K * Real.exp (D * (2 + ‖s‖) ^ (3 / 2 : ℝ)) := by
  obtain ⟨a, ha, C, hC, h⟩ := theta_bound
  let D := 2 * (2 / a) ^ (1 / 2 : ℝ)
  let K := (C / 2) * (∫ x in Ioi (0 : ℝ), Real.exp (-(a / 2) * x))
  have ha2 : -(a / 2) < 0 := by linarith
  have hK : 0 < K := by
    dsimp [K]; rw [integral_exp_mul_Ioi ha2]; simp; positivity
  refine ⟨K, hK, D, by dsimp [D]; positivity, fun s ↦ ?_⟩
  rw [completedRiemannZeta₀, HurwitzZeta.completedHurwitzZetaEven₀, WeakFEPair.Λ₀, mellin, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  let f : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s / 2 - 1) • (HurwitzZeta.hurwitzEvenFEPair 0).f_modif x
  have hi : IntegrableOn f (Ioi 0) :=
    ((HurwitzZeta.hurwitzEvenFEPair 0).isStrongFEPair_toStrongFEPair.hasMellin (s / 2)).1
  have hExp := (integrableOn_exp_mul_Ioi ha2 0).const_mul (C * Real.exp (D * (2 + ‖s‖) ^ (3 / 2 : ℝ)))
  refine div_le_div_of_nonneg_right ((norm_integral_le_integral_norm f).trans
    (setIntegral_mono_on hi.norm hExp measurableSet_Ioi (fun x hx ↦
      theta_mellin_pointwise ha hC h s hx))) (by norm_num) |>.trans_eq ?_
  rw [integral_const_mul]
  dsimp [K]
  ring

private lemma xi_growth :
    ∃ C > 0, ∀ s : ℂ, ‖xi s‖ ≤ Real.exp (C * (2 + ‖s‖) ^ (3 / 2 : ℝ)) := by
  obtain ⟨K, hK, D, hD, h⟩ := completed_growth
  refine ⟨K + 3 + D, by positivity, fun s ↦ ?_⟩
  let u := 2 + ‖s‖
  have hu : 1 ≤ u := by dsimp [u]; linarith [norm_nonneg s]
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hup : u ≤ u ^ (3 / 2 : ℝ) := by
    conv => lhs; rw [← Real.rpow_one u]
    exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  have hlog : Real.log u ≤ u ^ (3 / 2 : ℝ) :=
    (Real.log_le_sub_one_of_pos hu0).trans ((sub_le_self _ zero_le_one).trans hup)
  have h1 : 1 ≤ Real.exp (D * u ^ (3 / 2 : ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
  have h2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hs1 : ‖s - 1‖ ≤ u := by
    calc
      _ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by dsimp [u]; norm_num; linarith
  have hs : ‖s‖ ≤ u := by dsimp [u]; linarith
  calc
    _ ≤ ‖s * (s - 1) * completedRiemannZeta₀ s‖ + 1 := by
      simpa [xi] using norm_add_le (s * (s - 1) * completedRiemannZeta₀ s) (1 : ℂ)
    _ ≤ u ^ 2 * (K * Real.exp (D * u ^ (3 / 2 : ℝ))) + 1 := by
      rw [norm_mul, norm_mul, pow_two]
      gcongr
      exact h s
    _ ≤ (1 + K) * u ^ 2 * Real.exp (D * u ^ (3 / 2 : ℝ)) := by
      have hh := mul_le_mul h2 h1 zero_le_one (by positivity)
      nlinarith
    _ ≤ _ := by
      rw [show 1 + K = Real.exp (Real.log (1 + K)) by rw [Real.exp_log (by positivity)],
        show u ^ 2 = Real.exp (2 * Real.log u) by
          rw [show 2 * Real.log u = Real.log u + Real.log u by ring, Real.exp_add, Real.exp_log hu0, pow_two],
        ← Real.exp_add, ← Real.exp_add]
      have hlogK := Real.log_le_sub_one_of_pos (show 0 < 1 + K by positivity)
      have hK' : K ≤ (K + 1) * u ^ (3 / 2 : ℝ) := by
        have : 1 ≤ u ^ (3 / 2 : ℝ) := Real.one_le_rpow hu (by norm_num)
        nlinarith
      exact Real.exp_le_exp.mpr (by dsimp [u] at *; nlinarith)

private lemma xi_two : xi 2 = (Real.pi : ℂ) / 3 := by
  have h := completedZeta_eq_tsum_of_one_lt_re (s := 2) (by norm_num)
  rw [← zeta_eq_tsum_one_div_nat_cpow (by norm_num : 1 < (2 : ℂ).re), riemannZeta_two] at h
  unfold xi
  have h' := completedRiemannZeta_eq (2 : ℂ)
  have he₁ : (2 : ℂ) / 2 = 1 := by norm_num
  have he₂ : -(2 : ℂ) / 2 = -1 := by norm_num
  rw [he₁, he₂, Gamma_one, cpow_neg_one] at h
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  calc
    _ = 2 * completedRiemannZeta 2 := by rw [h']; ring
    _ = _ := by rw [h]; field_simp [hp]; ring

private lemma xi_deriv_mid : deriv xi (1 / 2) = 0 := by
  have hpoint : 1 - (1 / 2 : ℂ) = 1 / 2 := by ring
  have h := (xi_diff (1 - 1 / 2)).hasDerivAt.comp (1 / 2)
    ((hasDerivAt_id (1 / 2 : ℂ)).const_sub 1)
  have heq : (fun s : ℂ ↦ xi (1 - s)) = xi := funext xi_symm
  have hd := h.deriv
  change deriv (fun s : ℂ ↦ xi (1 - s)) (1 / 2) = deriv xi (1 - 1 / 2) * (-1) at hd
  rw [heq, hpoint] at hd
  linear_combination hd / 2

private lemma log_second_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {C : ℝ} (hC : 0 < C)
    (hB : ∀ s : ℂ, (g s).re ≤ C * (2 + ‖s‖) ^ (3 / 2 : ℝ)) (z : ℂ) :
    deriv (deriv g) z = 0 := by
  let f : ℂ → ℂ := fun w ↦ g (w + z) - g z
  have hf : Differentiable ℂ f := (hg.comp ((differentiable_id).add_const z)).sub_const _
  have hf0 : f 0 = 0 := by simp [f]
  let D := C * (4 + ‖z‖) ^ (3 / 2 : ℝ) + ‖g z‖ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hCauchy (R : ℝ) (hR : 1 ≤ R) :
      ‖iteratedDeriv 2 f 0‖ ≤ 4 * D * R ^ (-(1 / 2) : ℝ) := by
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    have hRp : 0 < R ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hR0 _
    have hRp1 : 1 ≤ R ^ (3 / 2 : ℝ) := Real.one_le_rpow hR (by norm_num)
    have hM : 0 < D * R ^ (3 / 2 : ℝ) := mul_pos hD hRp
    have hmaps : Set.MapsTo f (Metric.ball 0 (2 * R)) {s : ℂ | s.re ≤ D * R ^ (3 / 2 : ℝ)} := by
      intro w hw
      have hw' : ‖w‖ ≤ 2 * R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact hw.le
      have hwz := norm_add_le w z
      have harg : 2 + ‖w + z‖ ≤ (4 + ‖z‖) * R := by
        have hmul := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 + ‖z‖ by positivity)
        linarith
      have hval := (hB (w + z)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity : 0 ≤ 2 + ‖w + z‖) harg (by norm_num : 0 ≤ (3 / 2 : ℝ))) hC.le)
      rw [Real.mul_rpow (by positivity) hR0.le] at hval
      change (g (w + z) - g z).re ≤ _
      rw [sub_re]
      have hzre := (neg_le_abs (g z).re).trans (abs_re_le_norm (g z))
      have hzB := mul_le_mul_of_nonneg_left hRp1 (norm_nonneg (g z))
      have hDD : D * R ^ (3 / 2 : ℝ) =
          C * ((4 + ‖z‖) ^ (3 / 2 : ℝ) * R ^ (3 / 2 : ℝ)) +
            ‖g z‖ * R ^ (3 / 2 : ℝ) + R ^ (3 / 2 : ℝ) := by dsimp [D]; ring
      rw [hDD]
      linarith
    have hbound : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖f w‖ ≤ 2 * (D * R ^ (3 / 2 : ℝ)) := by
      intro w hw
      have hwe : ‖w‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hwb : w ∈ Metric.ball (0 : ℂ) (2 * R) := by
        rw [Metric.mem_ball, dist_zero_right, hwe]
        linarith
      have hb := borelCaratheodory_zero hM hf.differentiableOn hmaps (by linarith) hwb hf0
      rw [hwe, show 2 * R - R = R by ring, mul_div_cancel_right₀ _ hR0.ne'] at hb
      exact hb
    have hh := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR0 hf.diffContOnCl hbound
    refine hh.trans_eq ?_
    norm_num
    rw [← Real.rpow_two]
    rw [show (2 * (2 * (D * R ^ (3 / 2 : ℝ)))) / R ^ (2 : ℝ) =
      4 * D * (R ^ (3 / 2 : ℝ) / R ^ (2 : ℝ)) by ring,
      ← Real.rpow_sub hR0]
    norm_num
  have ht : Tendsto (fun R : ℝ ↦ 4 * D * R ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (4 * D)
  have hle : ‖iteratedDeriv 2 f 0‖ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht ((eventually_ge_atTop 1).mono hCauchy)
  have hzero : iteratedDeriv 2 f 0 = 0 := norm_le_zero_iff.mp hle
  have he (w : ℂ) : deriv f w = deriv g (w + z) := by
    rw [show f = (fun w ↦ g (w + z) - g z) by rfl,
      deriv_sub_const, deriv_comp_add_const]
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext he, deriv_comp_add_const, zero_add] at hzero
  exact hzero

/-- A zero-free completed zeta function would have an affine logarithm by the growth bound. -/
private lemma exists_xi_zero : ∃ s : ℂ, xi s = 0 := by
  by_contra! hzero
  let L : ℂ → ℂ := fun z ↦ deriv xi z / xi z
  have hxD : Differentiable ℂ (deriv xi) :=
    fun z ↦ ((xi_diff.analyticAt z).deriv).differentiableAt
  have hL : Differentiable ℂ L := hxD.div xi_diff hzero
  obtain ⟨g, hg⟩ := hL.isExactOn_univ
  let k : ℂ → ℂ := fun z ↦ g z - g 0
  have hkD (z : ℂ) : HasDerivAt k (L z) z := (hg z (Set.mem_univ _)).sub_const _
  have hk : Differentiable ℂ k := fun z ↦ (hkD z).differentiableAt
  have hE : ∀ z : ℂ, xi z = Complex.exp (k z) := by
    let F : ℂ → ℂ := fun z ↦ xi z * Complex.exp (-k z)
    have hF : Differentiable ℂ F := xi_diff.mul hk.neg.cexp
    have hF' (z : ℂ) : deriv F z = 0 := by
      have h := ((xi_diff z).hasDerivAt.mul (hkD z).neg.cexp).deriv
      change deriv F z = deriv xi z * Complex.exp (-k z) + xi z * (Complex.exp (-k z) * (-L z)) at h
      rw [h]
      dsimp [L]
      field_simp [hzero z]
      ring
    intro z
    have hh : xi z * Complex.exp (-k z) = 1 := by
      simpa [F, k, xi] using is_const_of_deriv_eq_zero hF hF' z 0
    calc
      xi z = (xi z * Complex.exp (-k z)) * Complex.exp (k z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = _ := by rw [hh, one_mul]
  obtain ⟨C, hC, hB⟩ := xi_growth
  have hre (z : ℂ) : (k z).re ≤ C * (2 + ‖z‖) ^ (3 / 2 : ℝ) := by
    have h := hB z
    rw [hE, Complex.norm_exp] at h
    exact Real.exp_le_exp.mp h
  have hk' : Differentiable ℂ (deriv k) :=
    fun z ↦ ((hk.analyticAt z).deriv).differentiableAt
  have hk0 (z : ℂ) : deriv k z = 0 := by
    rw [is_const_of_deriv_eq_zero hk' (log_second_zero hk hC hre) z (1 / 2), (hkD _).deriv]
    change deriv xi (1 / 2) / xi (1 / 2) = 0
    rw [xi_deriv_mid, zero_div]
  have hkEq (z : ℂ) : k z = k 0 := is_const_of_deriv_eq_zero hk hk0 z 0
  have h2 : xi 2 = 1 := by rw [hE, hkEq]; simp [k]
  rw [xi_two] at h2
  have hh := congrArg Complex.re h2
  rw [div_ofNat_re, ofReal_re, one_re] at hh
  linarith [Real.pi_gt_three]

private lemma normalized_limit
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ ↦ (OMA.S_oeis_a380049.a n : ℝ))
      (fun n : ℕ ↦ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) / (-3 * (riemannZeta (1 / 2)).re))) :
    Tendsto (fun n : ℕ ↦ (OMA.S_oeis_a380049.a n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 (2 / (-3 * (riemannZeta (1 / 2)).re))) := by
  let p : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ)
  let d := -3 * (riemannZeta (1 / 2)).re
  have hp : ∀ᶠ n in atTop, p n ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (Real.rpow_pos_of_pos (by exact_mod_cast hn) _).ne'
  have he : (fun _ : ℕ ↦ 2 / d) =ᶠ[atTop]
      (fun n : ℕ ↦ (2 * p n / d) / p n) := by
    filter_upwards [hp] with n hn
    symm
    calc
      _ = (2 / d * p n) / p n := by ring
      _ = _ := mul_div_cancel_right₀ _ hn
  exact (h.div (IsEquivalent.refl (l := atTop) (u := p))).symm.tendsto_nhds
    (tendsto_const_nhds.congr' he)

/-- A zero of the completed zeta function contradicts the continued Mellin identity. -/
private lemma impossible_riesz_limit {c : ℂ}
    (h : Tendsto (fun x : ℝ ↦ riesz x / ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ)) atTop (𝓝 c)) :
    False := by
  obtain ⟨w, hw⟩ := exists_xi_zero
  obtain ⟨ρ, hr, hz⟩ : ∃ ρ : ℂ, 1 / 2 ≤ ρ.re ∧ xi ρ = 0 := by
    by_cases hq : 1 / 2 ≤ w.re
    · exact ⟨w, hq, hw⟩
    · exact ⟨1 - w, by simp; linarith, (xi_symm w).trans hw⟩
  have h1 : ρ ≠ 1 := by intro he; simp [he, xi] at hz
  have h0 : ρ ≠ 0 := ne_zero_of_re_pos (by linarith)
  have hr2 : 1 ≤ (2 * ρ).re := by simp; linarith
  have hR : regular (2 * ρ) * (ρ * (ρ - 1)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (xi_ne_zero_re_ge_one hr2) (inv_ne_zero
      (Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans_le hr2)))) (mul_ne_zero h0 (sub_ne_zero.mpr h1))
  have hzero : regular ρ = 0 := by simp [regular, hz]
  rcases lt_or_eq_of_le hr with hgt | hieq
  · apply hR
    simpa [hzero] using (transform_identity h hgt).symm
  have hh : ρ.re = 1 / 2 := hieq.symm
  have hcast : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using tendsto_nhdsWithin_of_tendsto_nhds (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    exact ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))
  have hdiff : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * regular (ρ + t))
      (𝓝[>] 0) (𝓝 (deriv regular ρ)) := by
    simpa [Function.comp_def, smul_eq_mul, hzero] using
      ((regular_diff ρ).hasDerivAt.tendsto_slope_zero.comp hcast)
  let P : ℂ → ℂ := fun s ↦ (s * (s + 1)) * (2 * s)
  have hp : Tendsto (fun t : ℝ ↦ P (ρ + t)) (𝓝[>] 0) (𝓝 (P ρ)) := by
    have hc : Continuous (fun t : ℝ ↦ P (ρ + t)) := by unfold P; fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt (x := (0 : ℝ))).tendsto
  have hleft : Tendsto (fun t : ℝ ↦
      transform (ρ + t) * ((ρ + t) * ((ρ + t) + 1)) * regular (ρ + t) *
        (2 * (ρ + t) * (2 * (ρ + t) - 1))) (𝓝[>] 0) (𝓝 0) := by
    have hprod := ((boundary_scaled h hh).mul hdiff).mul hp
    simp only [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (show 0 < t from ht))
    dsimp [P]
    field_simp [htC]
  have hcR : Continuous (fun t : ℝ ↦ regular (2 * (ρ + t)) * ((ρ + t) * (ρ + t - 1))) := by
    have hc : Continuous (fun t : ℝ ↦ (2 * (ρ + t) : ℂ)) := by fun_prop
    exact (regular_diff.continuous.comp hc).mul (by fun_prop)
  have hright : Tendsto (fun t : ℝ ↦
      transform (ρ + t) * ((ρ + t) * ((ρ + t) + 1)) * regular (ρ + t) *
        (2 * (ρ + t) * (2 * (ρ + t) - 1))) (𝓝[>] 0)
      (𝓝 (regular (2 * ρ) * (ρ * (ρ - 1)))) := by
    have htR := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ))
      (hcR.continuousAt (x := (0 : ℝ))).tendsto
    simp only [ofReal_zero, add_zero] at htR
    refine htR.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    have hpos : 0 < t := ht
    exact (transform_identity h (by simp [hh]; linarith : 1 / 2 < (ρ + (t : ℂ)).re)).symm
  exact hR (tendsto_nhds_unique hright hleft)

end

end Proof_S_oeis_a380049

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a380049.main) := by
  intro h
  exact Proof_S_oeis_a380049.impossible_riesz_limit
    (Proof_S_oeis_a380049.riesz_limit (Proof_S_oeis_a380049.normalized_limit h))
