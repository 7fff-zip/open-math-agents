import OMAStatements.S_oeis_a300399
import Mathlib

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### a Tauberian theorem for bounded coefficients -/

section taub
variable (c : ℕ → ℂ) (hc1 : ∀ n, ‖c n‖ ≤ 1) (g : ℂ → ℂ) (hg : ∀ s : ℂ, 1 ≤ s.re → ContinuousAt g s)
  (hL : ∀ s : ℂ, 1 < s.re → LSeries c s = g s)

noncomputable def Gz (p : ℝ × ℝ) : ℂ := g (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

include hg in
lemma Gz_cont : Continuous (Gz g) := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (hg _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

noncomputable def Mx (x : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊x⌋₊, c k

include hc1 in
lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : ‖Mx c x‖ ≤ x := by
  unfold Mx
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

include hc1 in
lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : ‖Mx c y - Mx c x‖ ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx c y - Mx c x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, c k := by
    unfold Mx
    rw [sub_eq_iff_eq_add, add_comm]
    have : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
      ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℂ := Mx c (Real.exp u) * (Real.exp (-u) : ℝ)

include hc1 in
lemma hh_abs (u : ℝ) : ‖hh c u‖ ≤ 1 := by
  unfold hh
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_right (Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh c u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

include hc1 in
lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : ‖hh c t - hh c u‖ ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh c t - hh c u = (Mx c (Real.exp t) - Mx c (Real.exp u)) * (Real.exp (-t) : ℝ) - Mx c (Real.exp u) * ((Real.exp (-u) - Real.exp (-t) : ℝ) : ℂ) := by
    unfold hh; push_cast; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff c hc1 (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hE.le, Real.norm_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

include hc1 in
lemma hh_osc (u t : ℝ) : ‖hh c t - hh c u‖ ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 c hc1 u t h
  · have := hh_osc1 c hc1 t u h
    rw [norm_sub_rev, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable (hh c) := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, c k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

include hc1 hL in
lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => hh c u * (Real.exp (-(σ * u)) : ℝ)) w = Gz g (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => hc1 k).trans ?_
    rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' c zero_le_one hs1 hO
  rw [hL s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg c v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) = Mx c (Real.exp v) := rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (Mx c (Real.exp v) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        Mx c (Real.exp v) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (Mx c (Real.exp v) * Complex.exp (v * (-(s + 1)))) = Mx c (Real.exp v) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs, h1]
  field_simp

include hc1 hg hL in
lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, hh c u * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz g (0, w)) (-t) := by
    intro t
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport (hc.mul_left)
    have hF : ∀ u : ℝ, 𝓕 ψt u = 𝓕 ψ (u - t) := by
      intro u
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext w
      simp only [hψt, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, (hh c u * (Real.exp (-(σ * u)) : ℝ)) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) := by
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs c hc1 u)
        · rw [hh_neg c u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • (hh c u * (Real.exp (-(σ * u)) : ℝ)) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace c hc1 g hL σ _ hσ] at hflip
      rw [← hflip]
      congr 1; funext u; ring
    have hKt : Integrable (fun u => 𝓕 ψ (u - t)) := hK.comp_sub_right t
    have hKm : AEStronglyMeasurable (fun u => 𝓕 ψ (u - t)) volume := hKt.aestronglyMeasurable
    -- limit along σ = 1/(n+1)
    set sg : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n => by simp only [hsg]; positivity
    have hsg1 : ∀ n, sg n ≤ 1 := fun n => by
      simp only [hsg]; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
      linarith
    have L1 : Tendsto (fun n => ∫ u : ℝ, (hh c u * (Real.exp (-(sg n * u)) : ℝ)) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, hh c u * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs c hc1 u) (Real.exp_pos _).le this
        · rw [hh_neg c u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        have h9 : Tendsto (fun n => Real.exp (-(sg n * u))) atTop (𝓝 (Real.exp (-(0 * u)))) := (hsg0.mul_const u).neg.rexp
        rw [zero_mul, neg_zero, Real.exp_zero] at h9
        have := ((Complex.continuous_ofReal.tendsto _).comp h9).const_mul (hh c u)
        rw [Complex.ofReal_one, mul_one] at this
        exact this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz g (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz g (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn (Gz_cont g hg).continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul ((Gz_cont g hg).comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact ((Gz_cont g hg).tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz g (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

include hc1 hg hL in
theorem hh_lim : Tendsto (hh c) atTop (𝓝 0) := by
  set φ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφc : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) := φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd with hF
  set ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ) with hψ
  have hFψ : (F : ℝ → ℂ) = ψ := rfl
  have hψ0 : ψ 0 = 1 := by
    simp only [hψ]
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; simp
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [hK, ← hFψ, SchwartzMap.fourier_coe]
  have hKi : Integrable K := by rw [hKS]; exact (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    have := (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
    rw [hKS]
    simpa using this
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [Real.fourierInv_eq] at h
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    rw [← hψ0]; exact h
  set B0 := ∫ v, ‖K v‖ with hB0
  set B1 := ∫ v, |v| * ‖K v‖ with hB1
  have hB1n : 0 ≤ B1 := integral_nonneg fun v => by positivity
  -- for every scale
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, hh c (t + v / L) * K v) atTop (𝓝 0) := by
    intro L hLp
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hLp, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hLp.ne').const_mul _
    have h := smooth c hc1 g hg hL ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => hh c (t + v) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, hh c u * (L * K (L * (u - t))) = ∫ v : ℝ, hh c (t + v) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => hh c (t + v) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hLp, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
    have e3 : ∫ x : ℝ, hh c (t + x / L) * (L * K (L * (x / L))) = L * ∫ x : ℝ, hh c (t + x / L) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hLp.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hLp, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hLp).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right]
  have hhi : Integrable (fun v : ℝ => hh c (t + v / L) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact ((hh_meas c).comp (by fun_prop)).aestronglyMeasurable
    · exact hh_abs c hc1 _
  have e : hh c t = ∫ v : ℝ, hh c t * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul]
    have := hh_osc c hc1 (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hLp]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖hh c t‖ ≤ ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ + ‖∫ v : ℝ, hh c (t + v / L) * K v‖ := by
    have := norm_add_le (hh c t - ∫ v : ℝ, hh c (t + v / L) * K v) (∫ v : ℝ, hh c (t + v / L) * K v)
    rwa [sub_add_cancel] at this
  linarith


include hc1 hg hL in
theorem Mx_lim : Tendsto (fun x : ℝ => Mx c x / x) atTop (𝓝 0) := by
  have h := (hh_lim c hc1 g hg hL).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx, Complex.ofReal_inv]; rfl

include hc1 hg hL in
theorem A_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, c k‖ / N) atTop (𝓝 0) := by
  have h := ((Mx_lim c hc1 g hg hL).comp tendsto_natCast_atTop_atTop (α := ℕ)).norm
  rw [norm_zero] at h
  refine h.congr fun N => ?_
  simp only [Function.comp]
  rw [norm_div, Complex.norm_real, Real.norm_natCast]
  unfold Mx
  rw [Nat.floor_natCast]

end taub
end PNTg

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ### Abel summation -/

lemma abelC (a : ℕ → ℂ) (g : ℕ → ℂ) (D : ℝ) (x : ℕ) : ∀ b, x < b → (∀ n, n ≤ b → ‖∑ k ∈ Icc 1 n, a k‖ ≤ D) →
    ‖∑ n ∈ Ioc x b, a n * g n‖ ≤ D * (‖g (x+1)‖ + ‖g b‖ + ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖) := by
  intro b hb hA
  set A : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, a k with hAd
  have key : ∀ b, x < b → ∑ n ∈ Ioc x b, a n * g n = A b * g b - A x * g (x+1) - ∑ n ∈ Ioo x b, A n * (g (n+1) - g n) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo x (x+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty, Nat.Ioc_succ_singleton, sum_singleton]
      simp only [hAd]
      rw [sum_Icc_succ_top (by omega)]; ring
    | succ b hb ih =>
      have h1 : Ioc x (b+1) = insert (b+1) (Ioc x b) := by ext y; simp only [mem_Ioc, mem_insert]; omega
      have h2 : Ioo x (b+1) = insert b (Ioo x b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h1, sum_insert (by simp), h2, sum_insert (by simp), ih]
      have : A (b+1) = A b + a (b+1) := by simp only [hAd]; rw [sum_Icc_succ_top (by omega)]
      rw [this]; ring
  rw [key b hb]
  have t1 : ‖A b * g b‖ ≤ D * ‖g b‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA b le_rfl) (norm_nonneg _)
  have t2 : ‖A x * g (x+1)‖ ≤ D * ‖g (x+1)‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA x hb.le) (norm_nonneg _)
  have t3 : ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ ≤ D * ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA n (mem_Ioo.1 hn).2.le) (norm_nonneg _)
  calc _ ≤ ‖A b * g b‖ + ‖A x * g (x+1)‖ + ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

lemma inner_sumC (h : ℕ → ℂ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n => n / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 hj
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma inv_sqrt_sum (a : ℕ) : ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ 2 * Real.sqrt a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
    have h1 : 0 < Real.sqrt ((a+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have e0 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by positivity)
    have e1 : Real.sqrt ((a+1 : ℕ):ℝ) ^ 2 = a + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have : 1 / Real.sqrt ((a+1 : ℕ):ℝ) ≤ 2 * Real.sqrt ((a+1 : ℕ):ℝ) - 2 * Real.sqrt a := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((a+1 : ℕ):ℝ) - Real.sqrt a)]
    linarith

lemma log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have e : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
  rw [e]; linarith

section chars
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)

noncomputable def cχ (n : ℕ) : ℂ := χ n * (ArithmeticFunction.moebius n : ℂ)

lemma chi_norm (n : ℕ) : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _

lemma c_norm (n : ℕ) : ‖cχ χ n‖ ≤ 1 := by
  unfold cχ
  rw [norm_mul, Complex.norm_intCast]
  refine mul_le_one₀ (chi_norm χ n) (abs_nonneg _) ?_
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

include hχ in
lemma c_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, cχ χ k‖ / N) atTop (𝓝 0) := by
  refine A_lim (cχ χ) (c_norm χ) (fun s => (DirichletCharacter.LFunction χ s)⁻¹) (fun s hs => ?_) (fun s hs => ?_)
  · exact ((DirichletCharacter.differentiable_LFunction hχ) s).continuousAt.inv₀ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs)
  · have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    show LSeries (cχ χ) s = (DirichletCharacter.LFunction χ s)⁻¹
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact eq_inv_of_mul_eq_one_right h

include hχ in
lemma c_unif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ ε * N := by
  obtain ⟨K, hK⟩ := ((c_lim χ hχ).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  have h1 : Tendsto (fun N : ℕ => ε * (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [h1.eventually_ge_atTop (K:ℝ)] with N hN n hn
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast hn
  by_cases h : n ≤ K
  · have h2 : (n:ℝ) ≤ K := by exact_mod_cast h
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => c_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Icc]; simp; linarith
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 := hK n (by omega)
    rw [div_lt_iff₀ hn0] at h2
    nlinarith

/-! ### character sums -/

lemma range_chi : ∑ m ∈ range q, χ (m : ZMod q) = ∑ x : ZMod q, χ x := by
  refine sum_nbij' (fun m => (m : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro m _; exact mem_univ _
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro m hm; exact ZMod.val_cast_of_lt (mem_range.1 hm)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro m _; rfl

include hχ in
lemma period (a : ℕ) : ∑ m ∈ range (q * a), χ (m : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    have : ∀ m ∈ range q, χ ((q * a + m : ℕ) : ZMod q) = χ (m : ZMod q) := by
      intro m _; push_cast; simp
    rw [sum_congr rfl this, range_chi, MulChar.sum_eq_zero_of_ne_one hχ]

include hχ in
lemma char_sum (K : ℕ) : ‖∑ m ∈ Icc 1 K, χ (m : ZMod q)‖ ≤ q + 1 := by
  have h1 : ∑ m ∈ range (K+1), χ (m : ZMod q) = ∑ m ∈ Icc 1 K, χ (m : ZMod q) + χ ((0:ℕ) : ZMod q) := by
    rw [sum_range_succ', range_eq_Ico, sum_Ico_add' (fun m : ℕ => χ (m : ZMod q)) 0 K 1]
    congr 1
  have h2 : ‖∑ m ∈ range (K+1), χ (m : ZMod q)‖ ≤ q := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hle : q * ((K+1) / q) ≤ K + 1 := Nat.mul_div_le _ _
    rw [← sum_range_add_sum_Ico _ hle, period χ hχ, zero_add]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => chi_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have := Nat.mod_lt (K+1) hq
    have h3 := Nat.div_add_mod (K+1) q
    exact_mod_cast (by omega : K + 1 - q * ((K+1) / q) ≤ q)
  have h3 : ∑ m ∈ Icc 1 K, χ (m : ZMod q) = ∑ m ∈ range (K+1), χ (m : ZMod q) - χ ((0:ℕ) : ZMod q) := by rw [h1]; ring
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have := chi_norm χ 0
  linarith

noncomputable def Bc (K : ℕ) : ℂ := ∑ m ∈ Icc 1 K, χ (m : ZMod q) * (Real.log m : ℂ)
noncomputable def Wl (K : ℕ) : ℝ := ∑ m ∈ Icc 1 K, Real.log m

lemma Wl_mono : Monotone Wl := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab) fun m _ _ => Real.log_natCast_nonneg m

lemma Wl_le (K : ℕ) : Wl K ≤ (K:ℝ) ^ 2 := by
  unfold Wl
  have : ∀ m ∈ Icc 1 K, Real.log m ≤ K := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.1 hm
    have h3 : (m:ℝ) ≤ K := by exact_mod_cast h2
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < m by exact_mod_cast h1)
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; nlinarith

lemma Bc_le_W (K : ℕ) : ‖Bc χ K‖ ≤ Wl K := by
  unfold Bc Wl
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

lemma Bc_diff (u v : ℕ) (huv : u ≤ v) : ‖Bc χ u - Bc χ v‖ ≤ Wl v - Wl u := by
  have hs : Icc 1 v = Icc 1 u ∪ Ioc u v := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 u) (Ioc u v) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have e1 : Bc χ v = Bc χ u + ∑ m ∈ Ioc u v, χ (m : ZMod q) * (Real.log m : ℂ) := by unfold Bc; rw [hs, sum_union hd]
  have e2 : Wl v = Wl u + ∑ m ∈ Ioc u v, Real.log m := by unfold Wl; rw [hs, sum_union hd]
  rw [e1, e2, sub_add_cancel_left, norm_neg, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

include hχ in
lemma Bc_log (K : ℕ) (hK : 1 ≤ K) : ‖Bc χ K‖ ≤ (q + 1) * (2 * Real.log K) := by
  have h := abelC (fun m => χ (m : ZMod q)) (fun m => (Real.log m : ℂ)) (q+1) 0 K hK (fun n _ => char_sum χ hχ n)
  have e : Ioc 0 K = Icc 1 K := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv : ∀ b, 0 < b → ∑ n ∈ Ioo 0 b, ‖((Real.log ((n+1 : ℕ):ℝ) : ℝ) : ℂ) - ((Real.log (n:ℝ) : ℝ) : ℂ)‖ ≤ Real.log b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo 0 1 = (∅ : Finset ℕ) := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo 0 (b+1) = insert b (Ioo 0 b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have hb0 : (0:ℝ) < b := by exact_mod_cast hb
      have hm : Real.log b ≤ Real.log ((b+1 : ℕ):ℝ) := Real.log_le_log hb0 (by push_cast; linarith)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have h3 := hv K hK
  have h4 : ‖((Real.log ((0 + 1 : ℕ):ℝ) : ℝ) : ℂ)‖ = 0 := by simp
  have h5 : ‖((Real.log (K:ℝ) : ℝ) : ℂ)‖ = Real.log K := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg K)]
  rw [h4, h5]
  linarith

/-! ### `ψ(x, χ) = o(x)` -/

noncomputable def Ps (N : ℕ) : ℂ := ∑ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

lemma Ps_eq (N : ℕ) : Ps χ N = ∑ d ∈ Icc 1 N, cχ χ d * Bc χ (N / d) := by
  have h1 : ∀ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ d ∈ Icc 1 N, if d ∣ n then cχ χ d * (χ ((n / d : ℕ) : ZMod q) * (Real.log ((n / d : ℕ):ℝ) : ℂ)) else 0 := by
    intro n hn
    obtain ⟨n1, n2⟩ := mem_Icc.1 hn
    have h : (ArithmeticFunction.vonMangoldt n : ℝ) = (((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * ArithmeticFunction.log) n := by
      rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)] at h
    have hset : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h n1, (Nat.le_of_dvd n1 h).trans n2⟩, h⟩
    rw [← sum_filter, hset, h]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hdn := (Nat.mem_divisors.1 hd).1
    have e : χ (n : ZMod q) = χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) := by
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdn]
    rw [e]
    unfold cχ
    rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
    push_cast
    ring
  unfold Ps
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have h2 := inner_sumC (fun k => cχ χ d * (χ (k : ZMod q) * (Real.log (k:ℝ) : ℂ))) N d (mem_Icc.1 hd).1
  rw [sum_filter] at h2
  rw [h2, ← mul_sum]; rfl

lemma tail_bd (N a : ℕ) (ha : 1 ≤ a) (haN : a < N) (D : ℝ) (hD : 0 ≤ D) (hA : ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ D) :
    ‖∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d)‖ ≤ D * (3 * Wl (N / a)) := by
  refine (abelC (cχ χ) (fun d => Bc χ (N / d)) D a N haN hA).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have m1 : N / (a+1) ≤ N / a := Nat.div_le_div_left (by omega) (by omega)
  have m2 : N / N ≤ N / a := Nat.div_le_div_left haN.le (by omega)
  have e1 := (Bc_le_W χ (N / (a+1))).trans (Wl_mono m1)
  have e2 := (Bc_le_W χ (N / N)).trans (Wl_mono m2)
  have hv : ∀ b, a < b → ∑ d ∈ Ioo a b, ‖Bc χ (N / (d+1)) - Bc χ (N / d)‖ ≤ Wl (N / (a+1)) - Wl (N / b) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo a (a+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo a (b+1) = insert b (Ioo a b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have := Bc_diff χ (N / (b+1)) (N / b) (Nat.div_le_div_left (by omega) (by omega))
      linarith
  have e3 := hv N haN
  have e4 : 0 ≤ Wl (N / N) := sum_nonneg fun m _ => Real.log_natCast_nonneg m
  have e5 := Wl_mono m1
  linarith

include hχ in
lemma head_bd (N a : ℕ) (haN : a ≤ N) : ‖∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (8 * (Real.sqrt N * Real.sqrt a)) := by
  have hterm : ∀ d ∈ Icc 1 a, ‖cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) := by
    intro d hd
    obtain ⟨d1, d2⟩ := mem_Icc.1 hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast d1
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hk : 1 ≤ N / d := Nat.div_pos (by omega) d1
    have hk0 : (0:ℝ) < ((N / d : ℕ):ℝ) := by exact_mod_cast hk
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (c_norm χ d)).trans ((Bc_log χ hχ _ hk).trans ?_)
    have h1 : Real.log ((N / d : ℕ):ℝ) ≤ Real.log ((N:ℝ) / d) := Real.log_le_log hk0 Nat.cast_div_le
    have h2 := log_le_sqrt ((N:ℝ) / d) (by positivity)
    rw [Real.sqrt_div hN0.le] at h2
    have h3 : (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) = ((q:ℝ)+1) * (2 * (2 * (Real.sqrt N / Real.sqrt d))) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  calc (q+1) * (4 * Real.sqrt N) * ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ (q+1) * (4 * Real.sqrt N) * (2 * Real.sqrt a) := mul_le_mul_of_nonneg_left (inv_sqrt_sum a) (by positivity)
    _ = _ := by ring

include hχ in
lemma Ps_lim : Tendsto (fun N : ℕ => ‖Ps χ N‖ / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- choose K with 8(q+1)/√K < ε/4
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((32 * ((q:ℝ)+1) / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hK2 : 2 < K := by exact_mod_cast hK2r
  have hKr : (0:ℝ) < K := by linarith
  have hKs : 32 * ((q:ℝ)+1) / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  set η : ℝ := ε / (4 * (3 * (2 * K) ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := ((c_unif χ hχ η hη0).and (eventually_ge_atTop (2 * K + 2))).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set a := N / K with ha
  have ha1 : 1 ≤ a := Nat.div_pos (by omega) (by omega)
  have haN : a < N := Nat.div_lt_self (by omega) (by omega)
  have ha2 : (a:ℝ) ≤ N / K := Nat.cast_div_le
  have hdiv : N / a ≤ 2 * K := by
    have h := Nat.lt_div_mul_add (a := N) (b := K) (by omega)
    rw [← ha] at h
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    nlinarith
  have hsplit : Ps χ N = ∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d) + ∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d) := by
    rw [Ps_eq]
    have : Icc 1 N = Icc 1 a ∪ Ioc a N := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have hh := head_bd χ hχ N a haN.le
  have ht := tail_bd χ N a ha1 haN (η * N) (by positivity) h1
  have b1 : ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ε / 4 * N := by
    have h3 : Real.sqrt a ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt a ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt a ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ((q:ℝ)+1) * (8 * (N / Real.sqrt K)) := by gcongr
      _ = 32 * ((q:ℝ)+1) * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : η * N * (3 * Wl (N / a)) ≤ ε / 4 * N := by
    have h3 : Wl (N / a) ≤ (2 * (K:ℝ)) ^ 2 := by
      refine (Wl_mono hdiv).trans ((Wl_le _).trans (le_of_eq ?_))
      push_cast; ring
    calc η * N * (3 * Wl (N / a)) ≤ η * N * (3 * (2 * (K:ℝ)) ^ 2) := by gcongr
      _ = ε / 4 * N := by rw [hη]; field_simp
  rw [dist_zero_right, norm_div, norm_norm, Real.norm_natCast, div_lt_iff₀ hNr, hsplit]
  have := norm_add_le (∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)) (∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d))
  have : 0 < ε * N := by positivity
  linarith

/-! ### primes -/

noncomputable def Tp (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)
noncomputable def Np (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q)

lemma Ps_Tp (N : ℕ) : ‖Ps χ N - Tp χ N‖ ≤ Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have e : Ps χ N - Tp χ N = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    unfold Ps Tp
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime]
    have : ∑ n ∈ (Icc 1 N).filter Nat.Prime, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) :=
      sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2]
    rw [this]; ring
  have hs : Ioc 0 N = Icc 1 N := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (chi_norm χ n)

include hχ in
lemma Tp_lim : Tendsto (fun N : ℕ => ‖Tp χ N‖ / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hb : Tendsto (fun N : ℕ => C * (1 / Real.sqrt N)) atTop (𝓝 (C * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  have h := (Ps_lim χ hχ).add hb
  rw [mul_zero, add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have h1 := (Ps_Tp χ N).trans (hC N)
  have h2 : ‖Tp χ N‖ ≤ ‖Ps χ N‖ + C * Real.sqrt N := by
    have := norm_sub_norm_le (Tp χ N) (Ps χ N)
    rw [norm_sub_rev] at this
    linarith
  have e : C * (1 / Real.sqrt N) = C * Real.sqrt N / N := by
    have := Real.mul_self_sqrt hN0.le
    rw [mul_one_div, div_eq_div_iff hs.ne' hN0.ne']
    rw [mul_assoc, this]
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right h2 hN0.le

end chars

noncomputable def pc (N : ℕ) : ℝ := (((Icc 1 N).filter Nat.Prime).card : ℝ)

lemma pc_eq (N : ℕ) : pc N = Nat.primeCounting N := by
  unfold pc
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩

lemma pc_small : Tendsto (fun N : ℕ => pc N / N) atTop (𝓝 0) := by
  have h1 := (Chebyshev.eventually_primeCounting_le one_pos)
  have h2 : Tendsto (fun N : ℕ => (Real.log 4 + 1) * (1 / Real.log N)) atTop (𝓝 ((Real.log 4 + 1) * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun N => by unfold pc; positivity) ?_ h2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1, eventually_gt_atTop 0] with N h3 hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_natCast] at h3
  rw [pc_eq, div_le_iff₀ hN0]
  refine h3.trans (le_of_eq (by ring))

lemma pc_big : ∀ᶠ N : ℕ in atTop, (N:ℝ) / 2 ≤ pc N * Real.log N := by
  have h1 : Tendsto (fun N : ℕ => Real.log ((N:ℝ) + 1) / ((N:ℝ) + 1)) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num)), eventually_ge_atTop 1] with N h2 hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_iff₀ (by linarith)] at h2
  have h3 := (Chebyshev.psi_ge N).trans (Chebyshev.psi_le_primeCounting_mul_log N)
  rw [← pc_eq] at h3
  have := Real.log_two_gt_d9
  nlinarith

lemma Q_lim : Tendsto (fun N : ℕ => (∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((16 / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hKr : (0:ℝ) < K := by linarith
  have hK0 : 0 < K := by exact_mod_cast hKr
  have hKs : 16 / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  obtain ⟨N0, hN0⟩ := ((pc_small.eventually (gt_mem_nhds (show 0 < ε / (4 * Real.log K) by positivity))).and (eventually_ge_atTop 1)).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_lt_iff₀ hNr] at h1
  have hterm0 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, 0 ≤ Real.log N - Real.log p := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    exact sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
  have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime, Real.log N - Real.log p ≤ (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) + Real.log K := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have hp0 : (0:ℝ) < p := by exact_mod_cast p1
    rw [← Real.log_div hNr.ne' hp0.ne']
    split_ifs with h
    · have := log_le_sqrt ((N:ℝ) / p) (by positivity)
      rw [Real.sqrt_div hNr.le] at this
      have e : 2 * Real.sqrt N * (1 / Real.sqrt p) = 2 * (Real.sqrt N / Real.sqrt p) := by ring
      rw [e]; linarith
    · rw [zero_add]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hp0]
      have h3 : N < K * p := by
        have := Nat.lt_of_not_le h
        rw [Nat.div_lt_iff_lt_mul hK0] at this
        rw [mul_comm]; exact this
      exact_mod_cast h3.le
  have hsum : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) ≤ 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) + pc N * Real.log K := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    have hsub : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) ≤ ∑ p ∈ Icc 1 (N / K), 2 * Real.sqrt N * (1 / Real.sqrt p) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      obtain ⟨h3, h4⟩ := mem_filter.1 hp
      exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h3).1).1, h4⟩
    refine hsub.trans ?_
    rw [← mul_sum]
    calc 2 * Real.sqrt N * ∑ d ∈ Icc 1 (N / K), 1 / Real.sqrt d ≤ 2 * Real.sqrt N * (2 * Real.sqrt ((N / K : ℕ):ℝ)) := mul_le_mul_of_nonneg_left (inv_sqrt_sum _) (by positivity)
      _ = _ := by ring
  have b1 : 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ ε / 4 * N := by
    have ha2 : ((N / K : ℕ):ℝ) ≤ N / K := Nat.cast_div_le
    have h3 : Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ 4 * (N / Real.sqrt K) := by gcongr
      _ = 16 * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : pc N * Real.log K ≤ ε / 4 * N := by
    have := mul_le_mul_of_nonneg_right h1.le hlK.le
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [dist_zero_right, norm_div, Real.norm_natCast, Real.norm_of_nonneg (sum_nonneg hterm0), div_lt_iff₀ hNr]
  have : 0 < ε * N := by positivity
  linarith

lemma Np_lim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : Tendsto (fun N : ℕ => Np χ N / pc N) atTop (𝓝 0) := by
  have h := ((Tp_lim χ hχ).add Q_lim).const_mul 2
  rw [add_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [pc_big, eventually_ge_atTop 2] with N h1 hN
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (0:ℝ) < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hpc : 0 < pc N := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hl.le
    linarith
  have e : (Real.log N : ℂ) * Np χ N = Tp χ N + ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * ((Real.log N - Real.log p : ℝ) : ℂ) := by
    unfold Np Tp
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    push_cast; ring
  have h2 : Real.log N * ‖Np χ N‖ ≤ ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) := by
    have e2 : Real.log N * ‖Np χ N‖ = ‖(Real.log N : ℂ) * Np χ N‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    rw [e2, e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)))
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have h3 : 0 ≤ Real.log N - Real.log p := sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
    exact mul_le_of_le_one_left h3 (chi_norm χ p)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpc.le, div_le_iff₀ hpc, ← add_div]
  set R := ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) with hR
  have hR0 : 0 ≤ R := le_trans (mul_nonneg hl.le (norm_nonneg _)) h2
  have h4 : R ≤ 2 * (R / N) * (pc N * Real.log N) := by
    calc R = 2 * (R / N) * (N / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : Real.log N * ‖Np χ N‖ ≤ Real.log N * (2 * (R / N) * pc N) := by
    refine h2.trans (h4.trans (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left h5 hl

/-- the prime number theorem in arithmetic progressions, relative form -/
theorem pnt_ap (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℝ) / pc N) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphiC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi.ne'
  have e : ∀ N : ℕ, (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℂ) = (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * Np χ N := by
    intro N
    unfold Np
    simp only [mul_sum]
    rw [sum_comm]
    have h1 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ∑ χ : DirichletCharacter ℂ q, 1 / (q.totient : ℂ) * (χ (a : ZMod q)⁻¹ * χ (p : ZMod q)) = if (p : ZMod q) = a then 1 else 0 := by
      intro p _
      rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      by_cases h : (p : ZMod q) = a
      · rw [if_pos h.symm, if_pos h]; field_simp
      · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]
    rw [sum_congr rfl h1, sum_boole, filter_filter]
  have hone : Tendsto (fun N : ℕ => Np (1 : DirichletCharacter ℂ q) N / pc N) atTop (𝓝 1) := by
    have hpctop : Tendsto pc atTop atTop := by
      have h2 := Nat.tendsto_primeCounting
      refine (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h2).congr fun N => (pc_eq N).symm
    have hb : Tendsto (fun N : ℕ => ((q:ℝ) + 1) / pc N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpctop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hpctop.eventually_gt_atTop 0] with N hN
    have hNC : (pc N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_sub_one hNC, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have e2 : Np (1 : DirichletCharacter ℂ q) N - (pc N : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((1 : DirichletCharacter ℂ q) (p : ZMod q) - 1) := by
      unfold Np pc
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [e2]
    have h3 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) - 1‖ ≤ if p ≤ q then 1 else 0 := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      by_cases hc : Nat.Coprime p q
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).2 hc), sub_self, norm_zero]
        split_ifs <;> norm_num
      · have hdvd : p ∣ q := by
          by_contra h
          exact hc ((Nat.Prime.coprime_iff_not_dvd hpp).2 h)
        rw [if_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd), MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime p q).1 h))]
        norm_num
    refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans ?_)
    rw [sum_boole]
    have : (((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card ≤ q := by
      have hsub : ((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q) ⊆ Icc 1 q := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h1).1).1, h2⟩
      have := card_le_card hsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    have : ((((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hall : Tendsto (fun N : ℕ => (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N)) atTop
      (𝓝 ((1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun χ _ => Tendsto.const_mul _ ?_)
    by_cases h : χ = 1
    · rw [if_pos h, h]; exact hone
    · rw [if_neg h]; exact Np_lim χ h
  have hval : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0) = ((1 / (q.totient : ℝ) : ℝ) : ℂ) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    have hu' : IsUnit (a : ZMod q)⁻¹ := by
      rw [isUnit_iff_exists_inv]
      exact ⟨(a : ZMod q), ZMod.inv_mul_of_unit _ hu⟩
    rw [MulChar.one_apply hu']
    push_cast; ring
  rw [hval] at hall
  have hre := (Complex.continuous_re.tendsto _).comp hall
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun N => ?_
  simp only [Function.comp]
  have e3 : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N) =
      ((((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card / pc N : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, e N, mul_div_assoc, sum_div]
    congr 1
    exact sum_congr rfl fun χ _ => by rw [mul_div_assoc]
  rw [e3, Complex.ofReal_re]

end PNTg

open PNTg Finset Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a300399.main := by
  have hinf : (setOf Nat.Prime).Infinite := Nat.infinite_setOf_prime
  have hset : ∀ M : ℕ, (range M).image (Nat.nth Nat.Prime) = (Icc 1 (Nat.nth Nat.Prime M - 1)).filter Nat.Prime := by
    intro M
    ext p
    simp only [mem_image, mem_range, mem_filter, mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have h1 := (Nat.nth_strictMono hinf) hk
      have h2 := Nat.nth_mem_of_infinite hinf k
      exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count h3⟩
      have h4 : Nat.nth Nat.Prime (Nat.count Nat.Prime p) < Nat.nth Nat.Prime M := by
        rw [Nat.nth_count h3]; omega
      exact (Nat.nth_strictMono hinf).lt_iff_lt.1 h4
  have hinj : Function.Injective (Nat.nth Nat.Prime) := Nat.nth_injective hinf
  have hpc : ∀ M : ℕ, pc (Nat.nth Nat.Prime M - 1) = M := by
    intro M
    unfold pc
    rw [← hset, card_image_of_injective _ hinj, card_range]
  have hcount : ∀ M : ℕ, ((range M).filter (fun k => Nat.nth Nat.Prime k % 10 = 7)).card =
      ((Icc 1 (Nat.nth Nat.Prime M - 1)).filter (fun p : ℕ => p.Prime ∧ (p : ZMod 10) = (7 : ℕ))).card := by
    intro M
    rw [← filter_filter, ← hset, filter_image, card_image_of_injective _ hinj]
    congr 1
    ext k
    simp only [mem_filter]
    rw [ZMod.natCast_eq_natCast_iff]
    rfl
  haveI : NeZero (10:ℕ) := ⟨by norm_num⟩
  have hap := pnt_ap 10 7 (by norm_num)
  have htop : Tendsto (fun n : ℕ => Nat.nth Nat.Prime (10 ^ n) - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    have h1 : 10 ^ n ≤ Nat.nth Nat.Prime (10 ^ n) := (Nat.nth_strictMono hinf).id_le _
    have h2 : n < 10 ^ n := Nat.lt_pow_self (by norm_num)
    simp only [id]
    omega
  have h := hap.comp htop
  have hlim : Tendsto (fun n : ℕ => (OMA.S_oeis_a300399.a n : ℝ) / 10 ^ n) atTop (𝓝 (1/4)) := by
    have e : (1:ℝ) / (Nat.totient 10 : ℝ) = 1/4 := by
      have : Nat.totient 10 = 4 := by decide
      rw [this]; norm_num
    rw [e] at h
    refine h.congr fun n => ?_
    simp only [Function.comp]
    rw [hpc, ← hcount]
    push_cast
    rfl
  have h2 := ((hlim.comp (tendsto_add_atTop_nat 1)).div hlim (by norm_num)).const_mul 10
  norm_num at h2
  refine h2.congr fun n => ?_
  try simp only [Function.comp, Pi.div_apply]
  rw [pow_succ]
  have : (10:ℝ) ^ n ≠ 0 := by positivity
  field_simp
