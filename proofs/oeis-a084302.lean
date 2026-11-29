import OMAStatements.S_oeis_a084302
import Mathlib

namespace PNT
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### boundary behaviour of `1 / (s ζ(s))` -/

noncomputable def qz (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma qz_cont (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h
    have h1 : Tendsto (fun s : ℂ => (s - 1) * ((s - 1) * riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
      have a : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
        have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := a.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
      rw [zero_mul] at this
      exact this
    rw [continuousAt_iff_punctured_nhds]
    have e : qz 1 = 0 := by simp [qz]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    have : s - 1 ≠ 0 := sub_ne_zero.2 hs'
    unfold qz
    rw [if_neg hs', mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · have h1 : ContinuousAt (fun s => (riemannZeta s)⁻¹) s :=
      (differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    unfold qz; rw [if_neg hz]

noncomputable def Gz (p : ℝ × ℝ) : ℂ := qz (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

lemma Gz_cont : Continuous Gz := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (qz_cont _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

/-! ### the summatory function -/

noncomputable def mu (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)
lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

noncomputable def Mx (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, mu k

lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : |Mx x| ≤ x := by
  unfold Mx
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |Mx y - Mx x| ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx y - Mx x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, mu k := by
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
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℝ := Mx (Real.exp u) * Real.exp (-u)

lemma hh_abs (u : ℝ) : |hh u| ≤ 1 := by
  unfold hh
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_right (Mx_abs (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : |hh t - hh u| ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh t - hh u = (Mx (Real.exp t) - Mx (Real.exp u)) * Real.exp (-t) - Mx (Real.exp u) * (Real.exp (-u) - Real.exp (-t)) := by
    unfold hh; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

lemma hh_osc (u t : ℝ) : |hh t - hh u| ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 u t h
  · have := hh_osc1 t u h
    rw [abs_sub_comm, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable hh := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, mu k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

/-! ### Laplace transform -/

lemma LS (s : ℂ) (hs : 1 < s.re) : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(ArithmeticFunction.moebius k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => ?_).trans ?_
    · rw [Complex.norm_intCast]; exact mu_abs k
    · rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' (fun n => (ArithmeticFunction.moebius n : ℂ)) zero_le_one hs1 hO
  rw [LS s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℂ)) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) = ((Mx (Real.exp v) : ℝ) : ℂ) := by
      unfold Mx mu; push_cast; rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (↑(Mx (Real.exp v)) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        ↑(Mx (Real.exp v)) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (↑(Mx (Real.exp v)) * Complex.exp (v * (-(s + 1)))) = ↑(Mx (Real.exp v)) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs]
  unfold qz
  rw [if_neg hne1, h1]
  field_simp

/-! ### smoothed vanishing -/

lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz (0, w)) (-t) := by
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
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) := by
        refine Integrable.ofReal ?_
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' (hh_meas.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        show ‖hh u * Real.exp (-(σ * u))‖ ≤ _
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs u)
        · rw [hh_neg u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace σ _ hσ] at hflip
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
    have L1 : Tendsto (fun n => ∫ u : ℝ, ((hh u * Real.exp (-(sg n * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact (Complex.measurable_ofReal.comp (hh_meas.mul (by fun_prop))).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs u) (Real.exp_pos _).le this
        · rw [hh_neg u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have : Tendsto (fun n => hh u * Real.exp (-(sg n * u))) atTop (𝓝 (hh u * Real.exp (-(0 * u)))) :=
          ((hsg0.mul_const u).neg.rexp).const_mul _
        rwa [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn Gz_cont.continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul (Gz_cont.comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact (Gz_cont.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

/-! ### conclusion -/

theorem hh_lim : Tendsto hh atTop (𝓝 0) := by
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
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    intro L hL
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hL, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hL.ne').const_mul _
    have h := smooth ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, (hh u : ℂ) * (L * K (L * (u - t))) = ∫ v : ℝ, (hh (t + v) : ℂ) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hL, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have e3 : ∫ x : ℝ, (hh (t + x / L) : ℂ) * (L * K (L * (x / L))) = L * ∫ x : ℝ, (hh (t + x / L) : ℂ) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hL.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hL).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right, Real.norm_eq_abs]
  simp only [Function.comp, abs_abs]
  have hhi : Integrable (fun v : ℝ => (hh (t + v / L) : ℂ) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact (Complex.measurable_ofReal.comp (hh_meas.comp (by fun_prop))).aestronglyMeasurable
    · rw [Complex.norm_real]; exact hh_abs _
  have e : (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := hh_osc (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hL]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖(hh t : ℂ)‖ ≤ ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ + ‖∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ := by
    have := norm_add_le ((hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
    rwa [sub_add_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  linarith

/-- `M(x) = o(x)` -/
theorem Mx_lim : Tendsto (fun x : ℝ => Mx x / x) atTop (𝓝 0) := by
  have h := hh_lim.comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx]; rfl

end PNT

namespace PNT
open Finset Filter MeasureTheory
open scoped Topology Real ArithmeticFunction.sigma ArithmeticFunction.Moebius

/-! ### power divisors -/

lemma inner_sum (h : ℕ → ℝ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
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

lemma pow_sum (e : ℕ) (w h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m => m ^ e ∣ n), w m * h (n / m ^ e) = ∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter, ← mul_sum, inner_sum h N (m ^ e) (Nat.one_le_pow _ _ (mem_Icc.1 hm).1)]

lemma div_lim (c : ℕ) (hc : 1 ≤ c) : Tendsto (fun N : ℕ => ((N / c : ℕ) : ℝ) / N) atTop (𝓝 (1 / c)) := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / c) (by positivity)).comp tendsto_natCast_atTop_atTop
  refine h1.congr fun N => ?_
  simp only [Function.comp]
  rw [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]

lemma pow_lim (e : ℕ) (he : 2 ≤ e) (w h : ℕ → ℝ) (hw : ∀ m, |w m| ≤ 1) (hh : ∀ m, |h m| ≤ 1) (c : ℝ)
    (hc : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, h j) / K) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j) / N) atTop (𝓝 (∑' m : ℕ, w (m+1) * (c / ((m + 1 : ℕ):ℝ) ^ e))) := by
  set H : ℕ → ℝ := fun K => ∑ j ∈ Icc 1 K, h j with hH
  have hHb : ∀ K, |H K| ≤ K := by
    intro K
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hh k).trans ?_)
    rw [sum_const, Nat.card_Icc]; simp
  have e1 : ∀ N : ℕ, (∑ m ∈ Icc 1 N, w m * H (N / m ^ e)) / N = ∑' m : ℕ, if m < N then w (m+1) * (H (N / (m+1) ^ e) / N) else 0 := by
    intro N
    rw [tsum_eq_sum (s := range N) (fun m hm => if_neg (by simpa using hm)), sum_div]
    rw [show Icc 1 N = (range N).map ⟨fun m => m + 1, add_left_injective 1⟩ by
      ext k; simp only [mem_Icc, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, h1, h2⟩; omega, sum_map]
    refine sum_congr rfl fun m hm => ?_
    rw [if_pos (mem_range.1 hm)]
    simp only [Function.Embedding.coeFn_mk]; ring
  have hgoal : Tendsto (fun N : ℕ => ∑' m : ℕ, if m < N then w (m+1) * (H (N / (m+1) ^ e) / N) else 0) atTop (𝓝 (∑' m : ℕ, w (m+1) * (c / ((m + 1 : ℕ):ℝ) ^ e))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ => 1 / ((m+1 : ℕ):ℝ) ^ e)
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega))) (fun m => ?_) (Eventually.of_forall fun N m => ?_)
    · have hp : 1 ≤ (m+1) ^ e := Nat.one_le_pow _ _ (by omega)
      have hdiv : Tendsto (fun N : ℕ => N / (m+1) ^ e) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
      have h2 := ((hc.comp hdiv).mul (div_lim ((m+1) ^ e) hp)).const_mul (w (m+1))
      rw [mul_one_div, Nat.cast_pow] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop m, hdiv.eventually_gt_atTop 0] with N h3 h4
      rw [if_pos h3]
      have h5 : ((N / (m+1) ^ e : ℕ):ℝ) ≠ 0 := by exact_mod_cast h4.ne'
      simp only [Function.comp, hH]
      field_simp
    · split_ifs with h1
      · have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hp : (0:ℝ) < ((m+1 : ℕ):ℝ) ^ e := by positivity
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hN]
        refine (mul_le_of_le_one_left (by positivity) (hw _)).trans ?_
        rw [div_le_div_iff₀ hN hp, one_mul]
        have h6 : ((N / (m+1) ^ e : ℕ):ℝ) * ((m+1 : ℕ):ℝ) ^ e ≤ N := by exact_mod_cast Nat.div_mul_le_self N ((m+1) ^ e)
        exact (mul_le_mul_of_nonneg_right (hHb _) hp.le).trans h6
      · rw [norm_zero]; positivity
  exact hgoal.congr fun N => (e1 N).symm

/-! ### squarefree numbers -/

open scoped Classical in
noncomputable def sf (n : ℕ) : ℝ := if Squarefree n then 1 else 0

lemma sf_abs (n : ℕ) : |sf n| ≤ 1 := by unfold sf; split_ifs <;> simp

lemma sq_dvd (b s q : ℕ) (hs : 0 < s) (hq : Squarefree q) (hd : b ^ 2 ∣ s ^ 2 * q) : b ∣ s := by
  set g := Nat.gcd b s with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right b hs
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b s
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right b s
  rw [← hg] at hb' hs'
  have hcop : Nat.Coprime b' s' := by
    have := Nat.coprime_div_gcd_div_gcd (m := b) (n := s) hg0
    rw [← hg] at this
    rwa [hb', hs', Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  rw [hb', hs', mul_pow, mul_pow, mul_assoc] at hd
  have h1 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hg0 2) hd
  have h2 : b' ^ 2 ∣ q := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left h1
  have h3 : IsUnit b' := hq b' (by rwa [← sq])
  rw [Nat.isUnit_iff.1 h3, mul_one] at hb'
  rw [hb']; exact hg ▸ Nat.gcd_dvd_right b s

lemma mu_divisors (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  unfold mu
  have h2 : ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

lemma sf_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) : sf n = ∑ m ∈ (Icc 1 N).filter (fun m => m ^ 2 ∣ n), mu m * (1:ℝ) := by
  obtain ⟨q, s, hq0, hs0, hqs, hq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset : (Icc 1 N).filter (fun m => m ^ 2 ∣ n) = s.divisors := by
    ext m
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨sq_dvd m s q hs0 hq (by rw [hqs]; exact h2), hs0.ne'⟩
    · rintro ⟨h1, _⟩
      have h2 : m ^ 2 ∣ n := by rw [← hqs]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) q
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h1 hs0
      refine ⟨⟨hm0, ?_⟩, h2⟩
      have := Nat.le_of_dvd hn h2
      nlinarith
  simp only [mul_one]
  rw [hset, mu_divisors s hs0]
  unfold sf
  by_cases h : s = 1
  · rw [if_pos h, if_pos]
    rw [← hqs, h]; simpa using hq
  · rw [if_neg h, if_neg]
    intro hsq
    have := hsq s (by rw [← hqs, ← sq]; exact dvd_mul_right _ _)
    exact h (Nat.isUnit_iff.1 this)

lemma mu_tsum : ∑' m : ℕ, mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) = 6 / π ^ 2 := by
  have h := LS 2 (by norm_num)
  rw [riemannZeta_two] at h
  have hsum : Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) := ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by norm_num)
  unfold LSeries at h
  rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add] at h
  have e : ∀ m : ℕ, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 (m+1) = ((mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) : ℝ) : ℂ) := by
    intro m
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m)]
    unfold mu
    have : ((m + 1 : ℕ) : ℂ) ^ (2:ℂ) = ((m + 1 : ℕ) : ℂ) ^ 2 := Complex.cpow_ofNat _ 2
    rw [this]
    push_cast
    ring
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  have h2 : ((∑' m : ℕ, mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) : ℝ) : ℂ) = ((6 / π ^ 2 : ℝ) : ℂ) := by
    rw [h]; push_cast; rw [inv_div]
  exact_mod_cast h2

lemma sf_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, sf j) / K) atTop (𝓝 (6 / π ^ 2)) := by
  have h1 : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, (1:ℝ)) / K) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : (K:ℝ) ≠ 0 := by positivity
    rw [sum_const, Nat.card_Icc]; simp [this]
  have h := pow_lim 2 le_rfl mu (fun _ => 1) mu_abs (fun _ => by simp) 1 h1
  rw [mu_tsum] at h
  refine h.congr fun N => ?_
  rw [← pow_sum 2 mu (fun _ => 1) N]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [sf_eq n N (mem_Icc.1 hn).1 (mem_Icc.1 hn).2]

lemma mu_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, mu j) / K) atTop (𝓝 0) := by
  refine (Mx_lim.comp tendsto_natCast_atTop_atTop).congr fun K => ?_
  simp only [Function.comp]
  unfold Mx
  rw [Nat.floor_natCast]

/-! ### the divisor function modulo 3 -/

def chi (k : ℕ) : ℤ := if k % 3 = 0 then 0 else if k % 3 = 1 then 1 else -1

lemma chi_mul (a b : ℕ) : chi (a * b) = chi a * chi b := by
  unfold chi
  rw [Nat.mul_mod]
  have ha : a % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hb : b % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize a % 3 = x at *
  generalize b % 3 = y at *
  interval_cases x <;> interval_cases y <;> decide

noncomputable def fA : ArithmeticFunction ℤ := ⟨fun n => if n = 0 then 0 else chi (σ 0 n), by simp⟩

open scoped Classical in
noncomputable def Cb : ArithmeticFunction ℤ := ⟨fun n => if n ≠ 0 ∧ ∃ c, c ^ 3 = n then 1 else 0, by simp⟩

lemma fA_apply (n : ℕ) (hn : n ≠ 0) : fA n = chi n.divisors.card := by
  show (if n = 0 then 0 else chi (σ 0 n)) = _
  rw [if_neg hn, ArithmeticFunction.sigma_zero_apply]

lemma fA_mult : fA.IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · rw [fA_apply 1 one_ne_zero]; simp [chi]
  · by_cases hm : m = 0
    · subst hm; simp
    by_cases hn : n = 0
    · subst hn; simp
    show (if m * n = 0 then 0 else chi (σ 0 (m * n))) = (if m = 0 then 0 else chi (σ 0 m)) * (if n = 0 then 0 else chi (σ 0 n))
    rw [if_neg hm, if_neg hn, if_neg (Nat.mul_ne_zero hm hn), ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hmn, chi_mul]

lemma Cb_apply (n : ℕ) [Decidable (n ≠ 0 ∧ ∃ c, c ^ 3 = n)] : Cb n = if n ≠ 0 ∧ ∃ c, c ^ 3 = n then 1 else 0 := by
  unfold Cb
  simp only [ArithmeticFunction.coe_mk]
  congr

lemma Cb_mult : Cb.IsMultiplicative := by
  classical
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · rw [Cb_apply, if_pos ⟨one_ne_zero, 1, by norm_num⟩]
  rw [Cb_apply, Cb_apply, Cb_apply]
  have hc : ∀ {m n : ℕ}, m.Coprime n → (∃ c, c ^ 3 = m * n) → ∃ c, c ^ 3 = m := by
    intro m n hmn ⟨c, hc⟩
    obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (a := m) (b := n) (c := c) (k := 3)
      (by rw [show gcd m n = Nat.gcd m n from rfl, hmn]; exact isUnit_one) hc.symm
    exact ⟨d, hd.symm⟩
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  by_cases h1 : ∃ c, c ^ 3 = m
  · by_cases h2 : ∃ c, c ^ 3 = n
    · obtain ⟨a, ha⟩ := id h1
      obtain ⟨b, hb⟩ := id h2
      rw [if_pos ⟨Nat.mul_ne_zero hm hn, a * b, by rw [mul_pow, ha, hb]⟩, if_pos ⟨hm, h1⟩, if_pos ⟨hn, h2⟩]; norm_num
    · rw [if_neg (fun h => h2 (hc hmn.symm (by rw [mul_comm]; exact h.2))), if_neg (c := n ≠ 0 ∧ ∃ c, c ^ 3 = n) (fun h => h2 h.2), mul_zero]
  · rw [if_neg (fun h => h1 (hc hmn h.2)), if_neg (fun h => h1 h.2), zero_mul]

lemma Cb_pp {p : ℕ} (hp : p.Prime) (i : ℕ) : Cb (p ^ i) = if 3 ∣ i then 1 else 0 := by
  classical
  rw [Cb_apply]
  have hne : p ^ i ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases he : 3 ∣ i
  · obtain ⟨j, hj⟩ := he
    rw [if_pos ⟨hne, p ^ j, by rw [hj, ← pow_mul, mul_comm]⟩, if_pos ⟨j, hj⟩]
  · rw [if_neg, if_neg he]
    rintro ⟨_, c, hc⟩
    have hd : c ∣ p ^ i := by rw [← hc]; exact dvd_pow_self c (by norm_num)
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
    rw [← pow_mul] at hc
    have := Nat.pow_right_injective hp.two_le hc
    exact he ⟨j, by omega⟩

/-- convolution with a function supported on exponents `0, 1` -/
lemma conv_pp (h : ArithmeticFunction ℤ) (h1 : h 1 = 1) (a : ℤ) (ha : ∀ p : ℕ, p.Prime → h p = a) (h0 : ∀ p k : ℕ, p.Prime → 2 ≤ k → h (p ^ k) = 0)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : (Cb * h) (p ^ k) = (if 3 ∣ k then 1 else 0) + a * (if 1 ≤ k ∧ 3 ∣ k - 1 then 1 else 0) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Cb a * h b), Nat.sum_divisors_prime_pow hp]
  have e : ∀ i ∈ range (k+1), Cb (p ^ i) * h (p ^ k / p ^ i) = (if 3 ∣ i then 1 else 0) * h (p ^ (k - i)) := by
    intro i hi
    rw [Cb_pp hp, Nat.pow_div (by have := mem_range.1 hi; omega) hp.pos]
  rw [sum_congr rfl e]
  cases k with
  | zero =>
    rw [sum_range_one]; simp [h1]
  | succ k =>
    rw [sum_range_succ, sum_range_succ, sum_eq_zero, zero_add]
    · rw [Nat.sub_self, pow_zero, h1, show k + 1 - k = 1 by omega, pow_one, ha p hp, Nat.add_sub_cancel]
      rw [if_congr (show (1 ≤ k + 1 ∧ 3 ∣ k) ↔ 3 ∣ k by constructor; exact fun h => h.2; exact fun h => ⟨by omega, h⟩) rfl rfl]
      ring
    · intro i hi
      rw [h0 p _ hp (by have := mem_range.1 hi; omega), mul_zero]

lemma fA_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : fA (p ^ k) = chi (k + 1) := by
  rw [fA_apply _ (pow_ne_zero _ hp.ne_zero), Nat.divisors_prime_pow hp, card_map, card_range]

lemma f_eq : fA = Cb * ArithmeticFunction.moebius := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ fA_mult _ (Cb_mult.mul ArithmeticFunction.isMultiplicative_moebius)]
  intro p k hp
  rw [conv_pp ArithmeticFunction.moebius (by simp) (-1) (fun p hp => ArithmeticFunction.moebius_apply_prime hp)
    (fun p k hp hk => by rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]) hp, fA_pp hp]
  unfold chi
  split_ifs <;> first | omega | rfl

noncomputable def mu2 : ArithmeticFunction ℤ := ArithmeticFunction.pmul ArithmeticFunction.moebius ArithmeticFunction.moebius

lemma g_eq : ArithmeticFunction.pmul fA fA = Cb * mu2 := by
  have hm2 : mu2.IsMultiplicative := ArithmeticFunction.isMultiplicative_moebius.pmul ArithmeticFunction.isMultiplicative_moebius
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ (fA_mult.pmul fA_mult) _ (Cb_mult.mul hm2)]
  intro p k hp
  rw [conv_pp mu2 (by simp [mu2, ArithmeticFunction.pmul_apply]) 1 (fun p hp => by simp [mu2, ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_apply_prime hp])
    (fun p k hp hk => by rw [mu2, ArithmeticFunction.pmul_apply, ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]; rfl) hp,
    ArithmeticFunction.pmul_apply, fA_pp hp]
  unfold chi
  split_ifs <;> first | omega | rfl

lemma mu2_sf (n : ℕ) : (mu2 n : ℝ) = sf n := by
  unfold mu2 sf
  rw [ArithmeticFunction.pmul_apply]
  split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]; norm_num
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]; norm_num

lemma conv_cube (h : ArithmeticFunction ℤ) (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) :
    ((Cb * h) n : ℝ) = ∑ m ∈ (Icc 1 N).filter (fun m => m ^ 3 ∣ n), (1:ℝ) * (h (n / m ^ 3) : ℝ) := by
  classical
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => Cb a * h b)]
  push_cast
  have hinj : Set.InjOn (fun m : ℕ => m ^ 3) (((Icc 1 N).filter (fun m => m ^ 3 ∣ n) : Finset ℕ) : Set ℕ) := fun a _ b _ hab => Nat.pow_left_injective (by norm_num : 3 ≠ 0) hab
  have hsub : ((Icc 1 N).filter (fun m => m ^ 3 ∣ n)).image (fun m => m ^ 3) ⊆ n.divisors := by
    intro d hd
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hd
    exact Nat.mem_divisors.2 ⟨(mem_filter.1 hm).2, by omega⟩
  rw [← sum_subset hsub]
  · rw [sum_image hinj]
    refine sum_congr rfl fun m hm => ?_
    have hm1 := (mem_Icc.1 (mem_filter.1 hm).1).1
    rw [Cb_apply, if_pos ⟨by positivity, m, rfl⟩]; norm_num
  · intro d hd hnd
    rw [Cb_apply, if_neg]
    · norm_num
    · rintro ⟨h0, c, rfl⟩
      refine hnd (mem_image.2 ⟨c, mem_filter.2 ⟨mem_Icc.2 ⟨?_, ?_⟩, (Nat.mem_divisors.1 hd).1⟩, rfl⟩)
      · exact Nat.pos_of_ne_zero fun h => h0 (by rw [h]; norm_num)
      · have h1 := Nat.le_of_dvd hn (Nat.mem_divisors.1 hd).1
        have : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) c
        omega

noncomputable def z3 : ℝ := ∑' m : ℕ, (1:ℝ) / ((m + 1 : ℕ):ℝ) ^ 3

lemma f_lim : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (fA n : ℝ)) / N) atTop (𝓝 0) := by
  have h := pow_lim 3 (by norm_num) (fun _ => 1) mu (fun _ => by simp) mu_abs 0 mu_lim
  simp only [zero_div, mul_zero, tsum_zero] at h
  refine h.congr fun N => ?_
  rw [← pow_sum 3 (fun _ => 1) mu N]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [f_eq, conv_cube _ n N (mem_Icc.1 hn).1 (mem_Icc.1 hn).2]; rfl

lemma g_lim : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (fA n : ℝ) ^ 2) / N) atTop (𝓝 (6 / π ^ 2 * z3)) := by
  have h := pow_lim 3 (by norm_num) (fun _ => 1) sf (fun _ => by simp) sf_abs _ sf_lim
  have e : ∑' m : ℕ, (1:ℝ) * (6 / π ^ 2 / ((m + 1 : ℕ):ℝ) ^ 3) = 6 / π ^ 2 * z3 := by
    unfold z3
    rw [← tsum_mul_left]
    exact tsum_congr fun m => by ring
  rw [e] at h
  refine h.congr fun N => ?_
  rw [← pow_sum 3 (fun _ => 1) sf N]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have : (fA n : ℝ) ^ 2 = ((ArithmeticFunction.pmul fA fA n : ℤ) : ℝ) := by rw [ArithmeticFunction.pmul_apply]; push_cast; ring
  rw [this, g_eq, conv_cube _ n N (mem_Icc.1 hn).1 (mem_Icc.1 hn).2]
  exact sum_congr rfl fun m _ => by rw [mu2_sf]

end PNT

namespace PNT
open Finset Filter
open scoped Topology Real

lemma odd_sq (n : ℕ) (hn : n ≠ 0) (h : n.divisors.card % 2 = 1) : ∃ s, s ^ 2 = n := by
  by_contra hcon
  push Not at hcon
  have h0 : ∑ _d ∈ n.divisors, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) (fun d _ => by decide) (fun d hd _ he => ?_) (fun d hd => ?_) (fun d hd => ?_)
    · have hdn := (Nat.mem_divisors.1 hd).1
      have := Nat.mul_div_cancel' hdn
      rw [he] at this
      exact hcon d (by rw [sq]; exact this)
    · exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd).1, hn⟩
    · exact Nat.div_div_self (Nat.mem_divisors.1 hd).1 hn
  rw [sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h0
  omega

open scoped Classical in
lemma sq_small : Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun n => ∃ s, s ^ 2 = n)).card : ℝ) / N) atTop (𝓝 0) := by
  have hb : Tendsto (fun N : ℕ => 1 / Real.sqrt N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ hb
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hq : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hc : ((Icc 1 N).filter (fun n => ∃ s, s ^ 2 = n)).card ≤ Nat.sqrt N := by
    have hsub : (Icc 1 N).filter (fun n => ∃ s, s ^ 2 = n) ⊆ (Icc 1 (Nat.sqrt N)).image (fun s => s ^ 2) := by
      intro n hn
      obtain ⟨h1, s, rfl⟩ := mem_filter.1 hn
      obtain ⟨h2, h3⟩ := mem_Icc.1 h1
      refine mem_image.2 ⟨s, mem_Icc.2 ⟨Nat.pos_of_ne_zero fun h => by rw [h] at h2; norm_num at h2, ?_⟩, rfl⟩
      rw [Nat.le_sqrt']; exact h3
    have := (card_le_card hsub).trans card_image_le
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
  have h2 : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have h3 : (((Icc 1 N).filter (fun n => ∃ s, s ^ 2 = n)).card : ℝ) ≤ Real.sqrt N := le_trans (by exact_mod_cast hc) h2
  rw [div_le_div_iff₀ hN0 hq]
  have := Real.mul_self_sqrt hN0.le
  nlinarith

end PNT

open PNT Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a084302.main := by
  classical
  have h := ((g_lim.const_mul 3).add f_lim)
  have hz2 : OMA.S_oeis_a084302.zeta 2 = Real.pi ^ 2 / 6 := by
    unfold OMA.S_oeis_a084302.zeta
    have h1 := hasSum_zeta_two.summable.tsum_eq_zero_add
    rw [hasSum_zeta_two.tsum_eq] at h1
    rw [h1]; norm_num
  have e : (3:ℝ) * (6 / Real.pi ^ 2 * z3) + 0 = 3 * OMA.S_oeis_a084302.zeta 3 / OMA.S_oeis_a084302.zeta 2 := by
    rw [hz2]
    show (3:ℝ) * (6 / Real.pi ^ 2 * z3) + 0 = 3 * z3 / (Real.pi ^ 2 / 6)
    have := Real.pi_pos
    field_simp
    ring
  rw [e] at h
  have hd : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, (OMA.S_oeis_a084302.a n : ℝ)) / N - (3 * ((∑ n ∈ Finset.Icc 1 N, (fA n : ℝ) ^ 2) / N) + (∑ n ∈ Finset.Icc 1 N, (fA n : ℝ)) / N)) atTop (𝓝 0) := by
    have hb := sq_small.const_mul 10
    rw [mul_zero] at hb
    refine squeeze_zero_norm (fun N => ?_) hb
    have e2 : (∑ n ∈ Finset.Icc 1 N, (OMA.S_oeis_a084302.a n : ℝ)) / N - (3 * ((∑ n ∈ Finset.Icc 1 N, (fA n : ℝ) ^ 2) / N) + (∑ n ∈ Finset.Icc 1 N, (fA n : ℝ)) / N) =
        (∑ n ∈ Finset.Icc 1 N, ((OMA.S_oeis_a084302.a n : ℝ) - (3 * (fA n : ℝ) ^ 2 + fA n))) / N := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [e2, norm_div, Real.norm_natCast, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ n ∈ Finset.Icc 1 N, ‖(OMA.S_oeis_a084302.a n : ℝ) - (3 * (fA n : ℝ) ^ 2 + fA n)‖ ≤ if ∃ s, s ^ 2 = n then 10 else 0 := by
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
      rw [fA_apply n hn0]
      unfold OMA.S_oeis_a084302.a chi
      have h6 : n.divisors.card % 6 < 6 := Nat.mod_lt _ (by norm_num)
      have h3 : n.divisors.card % 3 = n.divisors.card % 6 % 3 := by omega
      have h2 : n.divisors.card % 2 = n.divisors.card % 6 % 2 := by omega
      have hsq := odd_sq n hn0
      rw [h2] at hsq
      rw [h3]
      generalize n.divisors.card % 6 = x at *
      by_cases hs : ∃ s, s ^ 2 = n
      · rw [if_pos hs]
        interval_cases x <;> norm_num
      · rw [if_neg hs]
        interval_cases x
        · norm_num
        · exact absurd (hsq rfl) hs
        · norm_num
        · exact absurd (hsq rfl) hs
        · norm_num
        · exact absurd (hsq rfl) hs
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.card_filter]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hs : ∃ s, s ^ 2 = n
    · rw [if_pos hs, if_pos hs, mul_one]
    · rw [if_neg hs, if_neg hs, mul_zero]
  have := hd.add h
  rw [zero_add] at this
  exact this.congr fun N => by ring
