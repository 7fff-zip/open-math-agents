import OMAStatements.S_mo_487221
import Mathlib

-- Credit: @RoaringRagnar
-- Source: https://mathoverflow.net/questions/487221

section
open Real MeasureTheory Set
namespace SignedMoment

noncomputable def kernel (s a t : ℝ) : ℝ :=
  (1 - exp (-(a * t))) * t ^ (-1 - s)

theorem kernel_dilate {s a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    kernel s a t = a ^ (1+s) * kernel s 1 (a*t) := by
  simp only [kernel, one_mul, Real.mul_rpow ha.le ht.le]
  calc
    _ = (a ^ (1+s) * a ^ (-1-s)) * ((1-exp (-(a*t)))*t^(-1-s)) := by
      rw [← Real.rpow_add ha]; simp
    _ = _ := by ring

theorem moment_scale {s a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi 0, kernel s a t) = a^s * ∫ t in Ioi 0, kernel s 1 t := by
  calc
    _ = ∫ t in Ioi 0, a^(1+s) * kernel s 1 (a*t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t ht => kernel_dilate ha ht
    _ = _ := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi (kernel s 1) 0 ha, mul_zero,
        smul_eq_mul, ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add ha]
      congr 2
      ring

theorem moment_at {p : ℝ} (hp : 2 < p) (x : ℝ) :
    (∫ t in Ioi 0, kernel (2/p) (|x|^p) t) =
      x^2 * ∫ t in Ioi 0, kernel (2/p) 1 t := by
  by_cases hx : x = 0
  · simp [hx, kernel, Real.zero_rpow (by linarith : p ≠ 0)]
  · rw [moment_scale (Real.rpow_pos_of_pos (abs_pos.mpr hx) _),
      ← Real.rpow_mul (abs_nonneg x), show p * (2 / p) = 2 by field_simp [show p ≠ 0 by linarith]]
    norm_num [sq_abs]

theorem five_moments {p : ℝ} (hp : 2 < p) (x : ℝ) :
    let M := fun z : ℝ => ∫ t in Ioi 0, kernel (2/p) (|z|^p) t
    M (x-2) - 4 * M (x-1) + 6 * M x - 4 * M (x+1) + M (x+2) = 0 := by
  dsimp
  simp_rw [moment_at hp]
  ring

theorem kernel_integrable {s a : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ a) :
    IntegrableOn (kernel s a) (Ioi 0) := by
  have hm : Measurable (kernel s a) := by unfold kernel; fun_prop
  have hpos (t : ℝ) (ht : 0 < t) : 0 ≤ kernel s a t :=
    mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith)))
      (Real.rpow_nonneg ht.le _)
  have h0 : IntegrableOn (kernel s a) (Ioc 0 1) := by
    apply (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
    refine (((intervalIntegral.integrableOn_Ioo_rpow_iff (s := -s) zero_lt_one).2
      (by linarith)).const_mul a).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos _ ht.1)]
    calc
      _ ≤ (a*t)*t^(-1-s) := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-(a*t))]) (Real.rpow_nonneg ht.1.le _)
      _ = a*t^(-s) := by
        rw [mul_assoc]
        congr 1
        calc
          t*t^(-1-s) = t^(1:ℝ)*t^(-1-s) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add ht.1]; ring_nf
  have h1 : IntegrableOn (kernel s a) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (a := -1-s) (by linarith) zero_lt_one).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos _ ht')]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht'.le _)
      (by linarith [Real.exp_pos (-(a*t))])
  exact (h0.union h1).mono_set Ioi_subset_Ioc_union_Ioi

noncomputable def diff4 (f : ℝ → ℝ) (x : ℝ) :=
  f (x-2) - 4*f (x-1) + 6*f x - 4*f (x+1) + f (x+2)

theorem zero_integral_diff {p : ℝ} (hp : 2 < p) (x : ℝ) :
    (∫ t in Ioi 0, diff4 (fun z => kernel (2/p) (|z|^p) t) x) = 0 := by
  have hp' : 0 < p := by linarith
  have h (z : ℝ) := kernel_integrable (a := |z|^p) (div_pos two_pos hp')
    ((div_lt_one hp').2 hp) (Real.rpow_nonneg (abs_nonneg _) _)
  dsimp [diff4]
  have h0 := h (x-2)
  have h1 := (h (x-1)).const_mul (4 : ℝ)
  have h2 := (h x).const_mul (6 : ℝ)
  have h3 := (h (x+1)).const_mul (4 : ℝ)
  have h4 := h (x+2)
  rw [show (∫ t in Ioi 0, kernel (2/p) (|x-2|^p) t - 4*kernel (2/p) (|x-1|^p) t +
        6*kernel (2/p) (|x|^p) t - 4*kernel (2/p) (|x+1|^p) t + kernel (2/p) (|x+2|^p) t) = _
      from integral_add (((h0.sub h1).add h2).sub h3) h4]
  have e3 := integral_sub ((h0.sub h1).add h2) h3
  have e2 := integral_add (h0.sub h1) h2
  have e1 := integral_sub h0 h1
  simp only [Pi.sub_apply, Pi.add_apply] at e3 e2 e1
  rw [e3,e2,e1]
  simp_rw [integral_const_mul]
  exact five_moments hp x

end SignedMoment
end

section
open Set Real
namespace SignedMoment

theorem forward_deriv {f g : ℝ → ℝ} (h : ∀ x > 0, HasDerivAt f (g x) x)
    (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt ((fwdDiff 1)^[n] f) (((fwdDiff 1)^[n] g) x) x := by
  induction n generalizing x with
  | zero => exact h x hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change HasDerivAt (fun y => ((fwdDiff 1)^[n] f) (y+1) - ((fwdDiff 1)^[n] f) y) _ x
    simpa [Function.comp_def, Pi.sub_def, fwdDiff] using ((ih (x := x+1) (by linarith)).comp x ((hasDerivAt_id x).add_const 1)).sub (ih hx)

theorem mean_forward (n : ℕ) (f : ℕ → ℝ → ℝ)
    (h : ∀ j < n, ∀ x > 0, HasDerivAt (f j) (f (j+1) x) x) {x : ℝ} (hx : 0 < x) :
    ∃ u ∈ Icc x (x+n), ((fwdDiff 1)^[n] (f 0)) x = f n u := by
  induction n generalizing x f with
  | zero => exact ⟨x, by simp, rfl⟩
  | succ n ih =>
    let F := (fwdDiff 1)^[n] (f 0)
    let G := (fwdDiff 1)^[n] (f 1)
    have d (u : ℝ) (hu : 0 < u) : HasDerivAt F (G u) u :=
      forward_deriv (h 0 (by omega)) n hu
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope F G (show x < x+1 by linarith)
      (fun u hu => (d u (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => d u (lt_trans hx hu.1))
    obtain ⟨u, hu, hu'⟩ := ih (fun j => f (j+1)) (fun j hj => h (j+1) (by omega))
      (lt_trans hx hy.1)
    refine ⟨u, ⟨hy.1.le.trans hu.1, ?_⟩, ?_⟩
    · push_cast; linarith [hu.2, hy.2]
    · rw [Function.iterate_succ_apply']
      change F (x+1) - F x = f (n+1) u
      have hh : G y = F (x+1) - F x := by simpa using he
      exact hh.symm.trans hu'

end SignedMoment
end

section
open Polynomial Real
namespace SignedMoment

noncomputable def polyStep (p j : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C p * X * (derivative P - P) - C j * P

noncomputable def profile (p t j : ℝ) (P : ℝ[X]) (u : ℝ) :=
  u^(-j) * exp (-(t*u^p)) * P.eval (t*u^p)

theorem profile_deriv (p t j : ℝ) (P : ℝ[X]) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (profile p t j P) (profile p t (j+1) (polyStep p j P) u) u := by
  have hz := (Real.hasDerivAt_rpow_const (p := p) (Or.inl hu.ne')).const_mul t
  have he := hz.neg.exp
  have hP := (P.hasDerivAt (t*u^p)).comp u hz
  have h := ((Real.hasDerivAt_rpow_const (p := -j) (Or.inl hu.ne')).mul he).mul hP
  convert! h using 1 <;> try rfl
  unfold profile polyStep
  simp only [eval_sub, eval_mul, eval_C, eval_X, Real.rpow_sub_one hu.ne']
  rw [show -(j+1) = -j-1 by ring, Real.rpow_sub_one hu.ne']
  simp only [Function.comp_apply, Pi.neg_apply, Pi.mul_apply]
  field_simp
  ring

noncomputable def jet (p : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | n+1 => polyStep p n (jet p n)

theorem jet_step (p t : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (profile p t n (jet p n)) (profile p t (n+1 : ℕ) (jet p (n+1)) u) u := by
  simpa only [Nat.cast_succ, jet] using profile_deriv p t n (jet p n) hu

theorem jet_zero_at_zero (p : ℝ) (n : ℕ) : (jet p (n+1)).eval 0 = 0 := by
  induction n with
  | zero => simp [jet, polyStep]
  | succ n ih =>
    change (polyStep p _ (jet p (n+1))).eval 0 = 0
    simp [polyStep, ih]

end SignedMoment
end

section
open Finset Polynomial Real
namespace SignedMoment

theorem monomial_envelope {n : ℕ} (hn : n ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    exp (-z) * z^n ≤ (n.factorial:ℝ) * (1-exp (-z)) := by
  have hin : ({0,n} : Finset ℕ) ⊆ range (n+1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp
  have h := (sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => z^k / (k.factorial:ℝ))
    hin (by intros; positivity)).trans (Real.sum_le_exp_of_nonneg hz (n+1))
  simp [hn.symm] at h
  have hf : (0:ℝ) < n.factorial := by positivity
  have ha : z^n ≤ (n.factorial:ℝ) * (exp z - 1) := by
    have hh : z^n / (n.factorial:ℝ) ≤ exp z - 1 := by linarith
    have hh' := (div_le_iff₀ hf).mp hh
    linarith
  have hb := mul_le_mul_of_nonneg_left ha (exp_pos (-z)).le
  have hc : exp (-z) * exp z = 1 := by rw [← exp_add]; simp
  nlinarith [congrArg (fun x : ℝ => (n.factorial:ℝ)*x) hc]

theorem polynomial_envelope (P : ℝ[X]) (hP : P.eval 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, 0 ≤ z → exp (-z) * |P.eval z| ≤ C * (1-exp (-z)) := by
  let I := range (P.natDegree+1)
  refine ⟨∑ k ∈ I, |P.coeff k| * (k.factorial:ℝ), by positivity, ?_⟩
  intro z hz
  have hab : |∑ k ∈ I, P.coeff k * z^k| ≤ ∑ k ∈ I, |P.coeff k| * z^k := by
    simpa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz] using
      norm_sum_le I (fun k => P.coeff k * z^k)
  rw [eval_eq_sum_range]
  change exp (-z) * |∑ k ∈ I, P.coeff k * z^k| ≤ _
  refine (mul_le_mul_of_nonneg_left hab (exp_pos _).le).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  by_cases h : k = 0
  · subst k
    have hh : P.coeff 0 = 0 := by simpa [coeff_zero_eq_eval_zero] using hP
    simp [hh]
  · have hh := mul_le_mul_of_nonneg_left (monomial_envelope h hz) (abs_nonneg (P.coeff k))
    linarith only [hh]

end SignedMoment
end

section
open Set Real MeasureTheory Polynomial ENNReal
namespace SignedMoment

noncomputable def weighted (p x t : ℝ) :=
  diff4 (fun z => kernel (2/p) (|z|^p) t) x

theorem weighted_int {p : ℝ} (hp : 2 < p) (x : ℝ) :
    IntegrableOn (weighted p x) (Ioi 0) := by
  have hp' : 0 < p := by linarith
  have h (z : ℝ) := kernel_integrable (a := |z|^p) (div_pos two_pos hp')
    ((div_lt_one hp').2 hp) (Real.rpow_nonneg (abs_nonneg _) _)
  exact (((((h (x-2)).sub ((h (x-1)).const_mul 4)).add ((h x).const_mul 6)).sub
    ((h (x+1)).const_mul 4)).add (h (x+2)))

theorem forward_four (f : ℝ → ℝ) (a : ℝ) :
    ((fwdDiff 1)^[4] f) a = f a - 4*f (a+1) + 6*f (a+2) - 4*f (a+3) + f (a+4) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, fwdDiff]
  ring_nf

theorem weighted_forward {p a t : ℝ} (ha : 0 ≤ a) :
    weighted p (a+2) t =
    -(((fwdDiff 1)^[4] (fun u : ℝ => exp (-(t*u^p)))) a) * t^(-1-2/p) := by
  have h1 : 0 ≤ a+1 := by linarith
  have h2 : 0 ≤ a+2 := by linarith
  have h3 : 0 ≤ a+3 := by linarith
  have h4 : 0 ≤ a+4 := by linarith
  simp only [weighted, diff4, kernel, forward_four, add_sub_cancel_right,
    show a+2-1=a+1 by ring, show a+2+1=a+3 by ring, show a+2+2=a+4 by ring,
    abs_of_nonneg ha, abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3, abs_of_nonneg h4]
  ring

theorem tail_pointwise {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ≥ (1:ℝ), ∀ t > 0,
      |weighted p (a+2) t| ≤ (C / a^4) * kernel (2/p) ((a+4)^p) t := by
  obtain ⟨C, hC, hbound⟩ := polynomial_envelope (jet p 4) (jet_zero_at_zero p 3)
  refine ⟨C, hC, ?_⟩
  intro a ha t ht
  have ha' : 0 < a := by linarith
  obtain ⟨u, hu, he⟩ := mean_forward 4 (fun j => profile p t j (jet p j))
    (fun j _ x hx => jet_step p t j hx) ha'
  have hu' : 0 < u := ha'.trans_le hu.1
  have hu4 : u ≤ a+4 := by norm_num at hu; exact hu.2
  have hfun : profile p t 0 (jet p 0) = fun u : ℝ => exp (-(t*u^p)) := by
    ext v; simp [profile, jet]
  rw [Nat.cast_zero, hfun] at he
  rw [weighted_forward ha'.le, he, abs_mul, abs_neg, abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  change |u^(-(4:ℝ))*exp (-(t*u^p))*(jet p 4).eval (t*u^p)| * _ ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu'.le _), abs_of_pos (exp_pos _)]
  have hz : 0 ≤ t*u^p := mul_nonneg ht.le (Real.rpow_nonneg hu'.le _)
  have hpow : u^(-(4:ℝ)) ≤ (a^4)⁻¹ := by
    rw [Real.rpow_neg hu'.le, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ ha'.le hu.1 4)
  have hmono : 1-exp (-(t*u^p)) ≤ 1-exp (-((a+4)^p*t)) := by
    have h := Real.rpow_le_rpow hu'.le hu4 (show 0 ≤ p by linarith)
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h ht.le]
  have hnon := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hz))
  unfold kernel
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le _)
  calc
    _ = u^(-(4:ℝ))*(exp (-(t*u^p))*|(jet p 4).eval (t*u^p)|) := by ring
    _ ≤ u^(-(4:ℝ))*(C*(1-exp (-(t*u^p)))) :=
      mul_le_mul_of_nonneg_left (hbound _ hz) (Real.rpow_nonneg hu'.le _)
    _ ≤ (a^4)⁻¹*(C*(1-exp (-((a+4)^p*t)))) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hmono hC) (mul_nonneg hC hnon) (by positivity)
    _ = _ := by ring

theorem tail_integrals {p : ℝ} (hp : 2 < p) :
    Summable fun n : ℕ => ∫ t in Ioi 0, ‖weighted p n t‖ := by
  obtain ⟨C, hC, hpt⟩ := tail_pointwise hp
  let K := ∫ t in Ioi 0, kernel (2/p) 1 t
  have hp' : 0 < p := by linarith
  have hK : 0 ≤ K := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by simpa using ht.le)))
      (Real.rpow_nonneg ht.le _)
  apply (summable_nat_add_iff 3).mp
  have hs := ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv (p := 2) |>.mpr (by decide))).mul_left (25*C*K)
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) ?_ hs
  intro n
  let a : ℝ := (n:ℝ)+1
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha' : 0 < a := by linarith
  have ha4 : 0 ≤ a+4 := by linarith
  have hi := (kernel_integrable (a := (a+4)^p) (div_pos two_pos hp')
    ((div_lt_one hp').mpr hp) (Real.rpow_nonneg ha4 _)).const_mul (C/a^4)
  change (∫ t in Ioi 0, ‖weighted p (↑(n+3 : ℕ)) t‖) ≤ _
  rw [show (↑(n+3 : ℕ):ℝ) = a+2 by simp [a]; ring]
  calc
    _ ≤ ∫ t in Ioi 0, (C/a^4)*kernel (2/p) ((a+4)^p) t :=
      setIntegral_mono_on ((weighted_int hp _).norm) hi measurableSet_Ioi (fun t ht => hpt a ha t ht)
    _ = (C/a^4)*((a+4)^2*K) := by
      rw [integral_const_mul]
      congr 1
      simpa [abs_of_nonneg ha4, K] using moment_at hp (a+4)
    _ ≤ (25*C*K) * ((a^2)⁻¹) := by
      have hh : (a+4)^2 ≤ (5*a)^2 := pow_le_pow_left₀ ha4 (by linarith) 2
      field_simp
      nlinarith [mul_nonneg (mul_nonneg hC hK) (sub_nonneg.mpr hh)]
    _ = _ := by simp [a]

theorem sum_integrable {F : ℕ → ℝ → ℝ} {μ : Measure ℝ}
    (hi : ∀ n, Integrable (F n) μ) (hs : Summable fun n => ∫ t, ‖F n t‖ ∂μ) :
    Integrable (fun t => ∑' n, F n t) μ := by
  have hi' (i : ℕ) : ∫⁻ t, ‖F i t‖ₑ ∂μ = ‖∫ t, ‖F i t‖ ∂μ‖ₑ := by
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hi i).norm, coe_nnreal_eq, coe_nnnorm]
    have hh : 0 ≤ ∫ t, |F i t| ∂μ := integral_nonneg fun t => abs_nonneg _
    simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hh]
  refine ⟨.tsum fun i => (hi i).1, ?_⟩
  dsimp [HasFiniteIntegral]
  apply lt_of_le_of_lt (lintegral_mono fun t => enorm_tsum_le_tsum_enorm)
  rw [lintegral_tsum (fun i => (hi i).1.enorm), funext hi', lt_top_iff_ne_top]
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)

end SignedMoment
end

section
open Set Real MeasureTheory
namespace SignedMoment

noncomputable def E (p t : ℝ) (n : ℕ) := exp (-(t*((2*n:ℝ)^p)))
noncomputable def O (p t : ℝ) (n : ℕ) := exp (-(t*((2*n+1:ℝ)^p)))

theorem pow_dom {p : ℝ} (hp : 2 < p) {b : ℝ} (hb : 1 ≤ b) :
    b ≤ b^p := by simpa using Real.rpow_le_rpow_of_exponent_le hb (show (1:ℝ) ≤ p by linarith)

theorem odd_le {p t : ℝ} (hp : 2 < p) (ht : 0 < t) (n : ℕ) :
    O p t n ≤ exp (-t) ^ (n+1) := by
  rw [← Real.exp_nat_mul]
  unfold O
  apply exp_le_exp.mpr
  have h : 1 ≤ (2*n+1:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (pow_dom hp h) ht.le,
    mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]

theorem sums_EO {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    Summable (E p t) ∧ Summable (O p t) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  constructor
  · apply Summable.of_nonneg_of_le (fun n => (exp_pos _).le) _ hg
    intro n
    rw [← Real.exp_nat_mul]
    apply exp_le_exp.mpr
    cases n with
    | zero => simp [Real.zero_rpow (by linarith : p ≠ 0)]
    | succ n =>
      push_cast
      have h : 1 ≤ (2*((n:ℝ)+1)) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [mul_le_mul_of_nonneg_left (pow_dom hp h) ht.le,
        mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) n)]
  · exact Summable.of_nonneg_of_le (fun n => (exp_pos _).le) (odd_le hp ht)
      ((summable_nat_add_iff 1).mpr hg)

theorem identify_EO {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    OMA.S_mo_487221.A p (t*2^p) = ∑' n, O p t n ∧
    OMA.S_mo_487221.B p (t*2^p) = (∑' n, E p t n)-1 := by
  constructor
  · apply tsum_congr
    intro n
    unfold O
    congr 1
    rw [show (2*n+1:ℝ) = 2*((n:ℝ)+1/2) by ring, Real.mul_rpow (by norm_num)
      (by positivity)]
    ring
  · have he := (sums_EO hp ht).1.tsum_eq_zero_add
    have h0 : E p t 0 = 1 := by simp [E, Real.zero_rpow (by linarith : p ≠ 0)]
    have he' : OMA.S_mo_487221.B p (t*2^p) = ∑' n, E p t (n+1) := by
      apply tsum_congr
      intro n
      unfold E
      push_cast
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ n+1)]
      congr 1
      ring
    rw [h0] at he
    linarith

theorem gap_large {p t : ℝ} (hp : 2 < p) (ht : 3 ≤ t) :
    (1:ℝ)/2 < (∑' n, E p t n) - ∑' n, O p t n := by
  have ht' : 0 < t := by linarith
  obtain ⟨he,ho⟩ := sums_EO hp ht'
  let q := exp (-t)
  have hq : 0 < q := exp_pos _
  have hq' : q < 1/3 := by
    dsimp [q]
    rw [Real.exp_neg, one_div]
    exact (inv_lt_inv₀ (exp_pos t) (by norm_num)).mpr (by linarith [add_one_le_exp t])
  have hq1 : q < 1 := by linarith
  have hs := summable_geometric_of_lt_one hq.le hq1
  have hsum : (∑' n, O p t n) ≤ q/(1-q) := by
    calc
      _ ≤ ∑' n : ℕ, q^(n+1) := ho.tsum_le_tsum (odd_le hp ht') ((summable_nat_add_iff 1).mpr hs)
      _ = _ := by simp_rw [pow_succ]; rw [tsum_mul_right, tsum_geometric_of_lt_one hq.le hq1]; ring
  have he' := he.le_tsum 0 (fun i _ => (Real.exp_pos _).le)
  have h0 : E p t 0 = 1 := by simp [E, Real.zero_rpow (by linarith : p ≠ 0)]
  rw [h0] at he'
  have hh : q/(1-q)<1/2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  linarith

end SignedMoment
end

section
open Set Real MeasureTheory Filter
namespace SignedMoment

noncomputable def pair (p : ℝ) (n : ℕ) (t : ℝ) :=
  weighted p (2*n+2) t - weighted p (2*n+3) t

noncomputable def total (p t : ℝ) :=
  weighted p 0 t - 2*weighted p 1 t + 2*∑' n, pair p n t

theorem pair_series {p : ℝ} (hp : 2 < p) :
    Summable fun n => ∫ t in Ioi 0, ‖pair p n t‖ := by
  have hs (j : ℕ) : Summable fun n : ℕ => ∫ t in Ioi 0, ‖weighted p (2*n+j) t‖ := by
    have h := (tail_integrals hp).comp_injective (i := fun n : ℕ => 2*n+j) (by intro a b he; change 2*a+j=2*b+j at he; omega)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_mul] using h
  refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) ?_ ((hs 2).add (hs 3))
  intro n
  simp only [Nat.cast_ofNat]
  rw [← integral_add (weighted_int hp _).norm (weighted_int hp _).norm]
  exact integral_mono (((weighted_int hp _).sub (weighted_int hp _)).norm)
    ((weighted_int hp _).norm.add (weighted_int hp _).norm) (fun t => norm_sub_le _ _)

theorem total_moment {p : ℝ} (hp : 2 < p) :
    IntegrableOn (total p) (Ioi 0) ∧ (∫ t in Ioi 0, total p t) = 0 := by
  have hi (n : ℕ) : IntegrableOn (pair p n) (Ioi 0) :=
    (weighted_int hp _).sub (weighted_int hp _)
  have hs := pair_series hp
  have hiS := sum_integrable hi hs
  have hbase := (weighted_int hp 0).sub ((weighted_int hp 1).const_mul 2)
  refine ⟨hbase.add (hiS.const_mul 2), ?_⟩
  have he := integral_tsum_of_summable_integral_norm hi hs
  have hz (x : ℝ) : (∫ t in Ioi 0, weighted p x t) = 0 := zero_integral_diff hp x
  have hpz (n : ℕ) : (∫ t in Ioi 0, pair p n t) = 0 := by
    unfold pair
    rw [integral_sub (weighted_int hp _) (weighted_int hp _), hz, hz, sub_zero]
  simp_rw [hpz] at he
  simp only [tsum_zero] at he
  have ha := integral_add hbase (hiS.const_mul 2)
  simp only [Pi.sub_apply] at ha
  unfold total
  rw [ha, integral_sub (weighted_int hp _) ((weighted_int hp _).const_mul 2)]
  simp only [integral_const_mul, hz, ← he]
  ring

theorem pair_as {p t : ℝ} (n : ℕ) :
    pair p n t =
      (E p t n - 5*O p t n + 10*E p t (n+1) - 10*O p t (n+1) +
        5*E p t (n+2) - O p t (n+2)) * (-t^(-1-2/p)) := by
  unfold pair
  rw [show (2*n+3:ℝ) = (2*n+1)+2 by ring, weighted_forward (by positivity : (0:ℝ) ≤ 2*n),
      weighted_forward (by positivity : (0:ℝ) ≤ 2*n+1)]
  simp only [forward_four, E, O, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring_nf

theorem total_as {p t : ℝ} (hp : 2 < p) (ht : 0 < t) :
    total p t = -(t^(-1-2/p)) * (32*((∑' n, E p t n) - ∑' n, O p t n) - 16) := by
  obtain ⟨he, ho⟩ := sums_EO hp ht
  have aux (f : ℕ → ℝ) (hf : Summable f) :
      HasSum (fun n => f (n+1)) ((∑' n, f n)-f 0) ∧
      HasSum (fun n => f (n+2)) ((∑' n, f n)-f 0-f 1) := by
    constructor
    · rw [show (∑' n, f n) - f 0 = ∑' n, f (n+1) by linarith [hf.tsum_eq_zero_add]]
      exact ((summable_nat_add_iff 1).mpr hf).hasSum
    · have h := hf.sum_add_tsum_nat_add 2
      simp [Finset.sum_range_succ] at h
      rw [show (∑' n, f n)-f 0-f 1 = ∑' n, f (n+2) by linarith]
      exact ((summable_nat_add_iff 2).mpr hf).hasSum
  obtain ⟨he1, he2⟩ := aux _ he
  obtain ⟨ho1, ho2⟩ := aux _ ho
  have hsum := (((((he.hasSum.sub (ho.hasSum.mul_left 5)).add (he1.mul_left 10)).sub
    (ho1.mul_left 10)).add (he2.mul_left 5)).sub ho2).mul_right (-t^(-1-2/p))
  have hsum' := hsum.tsum_eq
  have hb : weighted p 0 t - 2*weighted p 1 t =
      (-t^(-1-2/p))*(14*E p t 0 -22*O p t 0 +10*E p t 1 -2*O p t 1) := by
    norm_num [weighted, diff4, kernel, E, O, Real.zero_rpow (by linarith : p ≠ 0)]
    ring_nf
  have h0 : E p t 0 = 1 := by simp [E, Real.zero_rpow (by linarith : p ≠ 0)]
  unfold total
  simp_rw [pair_as]
  rw [hsum', hb, h0]
  ring

theorem answer (p : ℝ) (hp : 2 < p) :
    ∃ y : ℝ, 0 < y ∧ OMA.S_mo_487221.B p y + 1/2 < OMA.S_mo_487221.A p y := by
  by_contra! h
  obtain ⟨hi, hzero⟩ := total_moment hp
  have hneg : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun t => -(total p t) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    obtain ⟨ha,hb⟩ := identify_EO hp ht
    have hh := h (t*2^p) (mul_pos ht (Real.rpow_pos_of_pos (by norm_num) _))
    rw [ha, hb] at hh
    change 0 ≤ -(total p t)
    rw [total_as hp ht, neg_mul, neg_neg]
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (by linarith)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hneg hi.neg).mp
    (by simpa only [integral_neg, hzero, neg_zero])
  have hh := (ae_restrict_iff' measurableSet_Ioi).mp hz
  have hf : ∃ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo (3:ℝ) 4 := by
    rw [frequently_ae_iff]
    change volume (Ioo (3:ℝ) 4) ≠ 0
    norm_num [Real.volume_Ioo]
  obtain ⟨t, ht, he⟩ := (hf.and_eventually hh).exists
  have ht' : 0 < t := by linarith [ht.1]
  have he' : -(total p t) = 0 := he ht'
  rw [total_as hp ht', neg_mul, neg_neg] at he'
  have hpw := Real.rpow_pos_of_pos ht' (-1-2/p)
  have hgap := gap_large hp ht.1.le
  exact (ne_of_gt (mul_pos hpw (by linarith))) he'

end SignedMoment

theorem OMA.solution : type_of% @OMA.S_mo_487221.main := SignedMoment.answer
end
