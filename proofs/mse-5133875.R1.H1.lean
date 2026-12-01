import OMAReductions.R_mse_5133875_R1
import Mathlib

/-!
Proof of step mse-5133875.R1.H1 (Fourier tail estimate).

With m = n + 1, s = 1 + 4 pi^2 and S = sum over t of t^n e^(-t):
* Newton forward differences and the binomial series give Q n = (e-1)^m (S - n!).
* Poisson summation (Mathlib) for f(x) = max(x,0)^n e^(-x), whose Fourier transform is
  n!/(1 + 2 pi i xi)^m (complex Gamma integral by parts), gives S = sum over k in Z of n!/(1+2 pi i k)^m.
* The modes k = 0, 1, -1 give n! and 2 n! P n / s^m, so Q/L - P = (s^m/2) * (tail over |k| >= 2).
* |1 + 2 pi i k| >= 2 pi |k| and sum over j of (2/(j+2))^3 <= 2 bound the tail by (s/(4 pi))^m * 2 <= 2 (7/2)^m.
-/

open Set MeasureTheory Filter Topology Complex Real Finset OMA.S_mse_5133875

lemma norm_pow_exp_aux (n : ℕ) (a : ℂ) {x : ℝ} (hx : 0 ≤ x) :
    ‖(x:ℂ)^n * Complex.exp (-(a * x))‖ = x^n * Real.exp (-a.re * x) := by
  rw [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real, Real.norm_of_nonneg hx]
  congr 2
  simp [Complex.mul_re]

lemma tendsto_pow_exp_aux (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x^k * Real.exp (-b * x)) atTop (𝓝 0) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop k hb).tendsto_div_nhds_zero
  refine h.congr (fun x => ?_)
  rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul]

lemma integ_aux (n : ℕ) (a : ℂ) (ha : 0 < a.re) :
    IntegrableOn (fun x : ℝ => (x:ℂ)^n * Complex.exp (-(a * x))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := a.re)
    (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]) one_pos ha
  refine Integrable.mono' h ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ => (x:ℂ)^n * Complex.exp (-(a * x))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun x hx => ?_)
    rw [norm_pow_exp_aux n a (le_of_lt hx), Real.rpow_one, Real.rpow_natCast]

lemma gamma_c (a : ℂ) (ha : 0 < a.re) : ∀ n : ℕ,
    ∫ x in Ioi (0:ℝ), (x:ℂ)^n * Complex.exp (-(a * x)) = n.factorial / a^(n+1)
  | 0 => by
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    have := integral_exp_mul_complex_Ioi (a := -a) (by simpa using ha) 0
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    simp only [neg_mul] at this
    rw [this]; simp
  | n+1 => by
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    have ih := gamma_c a ha n
    have key := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
      (u := fun x : ℝ => (x:ℂ)^(n+1)) (u' := fun x : ℝ => ((n:ℂ)+1) * (x:ℂ)^n)
      (v := fun x : ℝ => -Complex.exp (-(a * x)) / a) (v' := fun x : ℝ => Complex.exp (-(a * x)))
      (fun x _ => by
        convert ((hasDerivAt_id x).ofReal_comp).pow (n+1) using 1
        all_goals first | rfl | (push_cast; simp))
      (fun x _ => by
        have h1 : HasDerivAt (fun x : ℝ => -(a * x)) (-a) x := by
          convert ((hasDerivAt_id x).ofReal_comp.const_mul a).neg using 1
          all_goals first | rfl | simp
        have := (h1.cexp).const_mul (-1/a)
        convert this using 1
        · funext y; field_simp
        · field_simp)
      (by simpa [Pi.mul_def] using integ_aux (n+1) a ha)
      (by
        have := (integ_aux n a ha).const_mul (-((n:ℂ)+1) / a)
        refine IntegrableOn.congr_fun this (fun x _ => ?_) measurableSet_Ioi
        simp only [Pi.mul_apply]; field_simp)
      (by
        have hc : Continuous (fun x : ℝ => (x:ℂ)^(n+1) * (-Complex.exp (-(a * x)) / a)) := by
          fun_prop
        have := hc.tendsto 0
        simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          not_false_eq_true, zero_pow, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds)
      (by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have := (tendsto_pow_exp_aux (n+1) ha).div_const ‖a‖
        rw [zero_div] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with x hx
        simp only [Pi.mul_apply]
        rw [mul_div_assoc', norm_div, mul_neg, norm_neg, norm_pow_exp_aux (n+1) a hx])
    simp only [sub_zero, zero_sub] at key
    rw [key]
    have : (fun x : ℝ => ((n:ℂ)+1) * (x:ℂ)^n * (-Complex.exp (-(a * x)) / a)) =
        fun x : ℝ => (-((n:ℂ)+1) / a) * ((x:ℂ)^n * Complex.exp (-(a * x))) := by
      funext x; field_simp
    rw [this, integral_const_mul, ih]
    push_cast [Nat.factorial_succ]
    field_simp
    ring

noncomputable def fpe (n : ℕ) : ℝ → ℂ := fun x => (((max x 0)^n * Real.exp (-x) : ℝ) : ℂ)

lemma fpe_cont (n : ℕ) : Continuous (fpe n) := by unfold fpe; fun_prop

lemma fpe_zero {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≤ 0) : fpe n x = 0 := by
  simp [fpe, max_eq_right hx, zero_pow (show n ≠ 0 by omega)]

lemma fpe_pos (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : fpe n x = ((x^n * Real.exp (-x) : ℝ) : ℂ) := by
  simp [fpe, max_eq_left hx]

lemma fpe_decay {n : ℕ} (hn : 1 ≤ n) : fpe n =O[cocompact ℝ] (fun x : ℝ => |x|^(-(2:ℝ))) := by
  rw [cocompact_eq_atBot_atTop, Asymptotics.isBigO_sup]
  constructor
  · apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [eventually_le_atBot 0] with x hx
    simp [fpe_zero hn hx]
  · apply Asymptotics.IsBigO.of_bound 1
    have h := tendsto_pow_exp_aux (n+2) one_pos
    filter_upwards [h.eventually (ge_mem_nhds one_pos), eventually_gt_atTop 0] with x h1 hx
    rw [fpe_pos n hx.le, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity), abs_of_pos hx, Real.rpow_neg hx.le, Real.rpow_two]
    calc x^n * Real.exp (-x) = (x^(n+2) * Real.exp (-1 * x)) * (x^2)⁻¹ := by
          field_simp; ring_nf
      _ ≤ 1 * (x^2)⁻¹ := by gcongr

lemma norm_one_add_ge (ξ : ℝ) : 1 ≤ ‖(1:ℂ) + 2 * π * I * ξ‖ ∧ 2 * π * |ξ| ≤ ‖(1:ℂ) + 2 * π * I * ξ‖ := by
  constructor
  · have := Complex.abs_re_le_norm ((1:ℂ) + 2 * π * I * ξ)
    simpa using this
  · have := Complex.abs_im_le_norm ((1:ℂ) + 2 * π * I * ξ)
    simp at this
    rw [abs_of_pos Real.pi_pos] at this
    linarith

lemma fpe_fourier {n : ℕ} (hn : 1 ≤ n) (w : ℝ) :
    FourierTransform.fourier (fpe n) w = n.factorial / (1 + 2 * π * I * w)^(n+1) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun v hv => by
    simp only [Set.mem_Ioi, not_lt] at hv; simp [fpe_zero hn hv])]
  rw [setIntegral_congr_fun measurableSet_Ioi
    (g := fun v : ℝ => (v:ℂ)^n * Complex.exp (-((1 + 2 * π * I * w) * v))) (fun v hv => ?_)]
  · exact gamma_c _ (by simp) n
  · simp only
    rw [fpe_pos n (le_of_lt hv), smul_eq_mul]
    push_cast
    rw [mul_comm, mul_assoc, ← Complex.exp_add]
    congr 2
    ring

lemma fpe_fourier_summable {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun k : ℤ => FourierTransform.fourier (fpe n) k) := by
  simp_rw [fpe_fourier hn]
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ => (n.factorial:ℝ) * |(k:ℝ)|^(-(2:ℝ)))
    ((Real.summable_abs_int_rpow one_lt_two).mul_left _) ?_
  filter_upwards [eventually_cofinite_ne 0] with k hk
  have hk1 : (1:ℝ) ≤ |(k:ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
  obtain ⟨h1, h2⟩ := norm_one_add_ge (k:ℝ)
  rw [Complex.ofReal_intCast] at h1 h2
  set z : ℂ := 1 + 2 * π * I * k
  have hz : |(k:ℝ)| ≤ ‖z‖ := by
    have : |(k:ℝ)| ≤ 2 * π * |(k:ℝ)| := by
      have := Real.pi_gt_three; nlinarith
    linarith
  rw [norm_div, norm_pow, Complex.norm_natCast, Real.rpow_neg (abs_nonneg _), Real.rpow_two,
    div_eq_mul_inv]
  gcongr
  calc |(k:ℝ)|^2 ≤ ‖z‖^2 := by gcongr
    _ ≤ ‖z‖^(n+1) := pow_le_pow_right₀ (by linarith) (by omega)

lemma poisson_S {n : ℕ} (hn : 1 ≤ n) :
    ((∑' t : ℕ, (t:ℝ)^n * Real.exp (-t) : ℝ) : ℂ) =
      ∑' k : ℤ, (n.factorial : ℂ) / (1 + 2 * π * I * k)^(n+1) := by
  have P := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable (fpe_cont n) one_lt_two
    (fpe_decay hn) (fpe_fourier_summable hn) 0
  have e0 : ∀ k : ℤ, fourier k ((0:ℝ) : UnitAddCircle) = 1 := fun k => by
    rw [QuotientAddGroup.mk_zero]; exact fourier_eval_zero k
  simp only [zero_add, e0, mul_one] at P
  have e1 : ∀ k : ℤ, FourierTransform.fourier (fpe n) (k:ℝ) =
      (n.factorial : ℂ) / (1 + 2 * π * I * k)^(n+1) := fun k => by
    rw [fpe_fourier hn, Complex.ofReal_intCast]
  simp only [e1] at P
  rw [← P]
  have hneg : ∀ t : ℕ, fpe n (((-((t:ℤ) + 1)) : ℤ) : ℝ) = 0 := fun t =>
    fpe_zero hn (by push_cast; linarith [(t.cast_nonneg : (0:ℝ) ≤ t)])
  have hpos : ∀ t : ℕ, fpe n (((t:ℤ)) : ℝ) = (((t:ℝ)^n * Real.exp (-t) : ℝ) : ℂ) := fun t => by
    rw [Int.cast_natCast]; exact fpe_pos n t.cast_nonneg
  have hsn : Summable (fun t : ℕ => fpe n ((t:ℤ):ℝ)) := by
    have := (Real.summable_pow_mul_exp_neg_nat_mul n one_pos).map Complex.ofRealHom
      Complex.continuous_ofReal
    refine this.congr (fun t => ?_)
    rw [hpos]; simp
  have hs2 : Summable (fun t : ℕ => fpe n (((-((t:ℤ) + 1)) : ℤ) : ℝ)) := by
    simp only [hneg]; exact summable_zero
  rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => fpe n k) hsn hs2]
  simp only [hneg, tsum_zero, add_zero, hpos, Complex.ofReal_tsum]

lemma Dk_eq (n k : ℕ) : ∑ j ∈ range (k+1), (-1:ℝ)^j * (k.choose j : ℝ) * (((k+1-j : ℕ) : ℝ))^n
    = (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 := by
  rw [fwdDiff_iter_eq_sum_shift, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simp at hj; omega
  rw [zsmul_eq_mul, nsmul_eq_mul, show k + 1 - 1 - j = k - j by omega, Nat.choose_symm hjk,
    show k + 1 - (k - j) = j + 1 by omega]
  push_cast
  ring

lemma newton (n t : ℕ) : ((t:ℝ)+1)^n =
    ∑ k ∈ range (n+1), (t.choose k : ℝ) * (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 := by
  have h := shift_eq_sum_fwdDiff_iter (1:ℝ) (fun r : ℝ => r^n) t 1
  simp only [nsmul_eq_mul, mul_one, nsmul_eq_mul] at h
  rw [add_comm, h]
  have hA : ∑ k ∈ range (t+1), (t.choose k : ℝ) * (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 =
      ∑ k ∈ range (t+n+2), (t.choose k : ℝ) * (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 := by
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k hk hk'
      simp at hk hk'
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hB : ∑ k ∈ range (n+1), (t.choose k : ℝ) * (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 =
      ∑ k ∈ range (t+n+2), (t.choose k : ℝ) * (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 := by
    apply Finset.sum_subset
    · intro k hk; simp at hk ⊢; omega
    · intro k hk hk'
      simp at hk hk'
      rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega)]; simp
  rw [hA, hB]

lemma hasSum_choose_geom (k : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz : z < 1) :
    HasSum (fun t : ℕ => (t.choose k : ℝ) * z^t) (z^k / (1 - z)^(k+1)) := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k (r := z)
    (by rw [Real.norm_of_nonneg hz0]; exact hz)
  rw [← hasSum_nat_add_iff' k]
  have h0 : ∑ i ∈ range k, (i.choose k : ℝ) * z^i = 0 := by
    apply Finset.sum_eq_zero; intro i hi; simp at hi
    rw [Nat.choose_eq_zero_of_lt hi]; simp
  rw [h0, sub_zero]
  have hf : (fun u : ℕ => (((u + k).choose k : ℕ) : ℝ) * z^(u+k)) =
      fun u => z^k * ((((u + k).choose k : ℕ) : ℝ) * z^u) := by funext u; rw [pow_add]; ring
  rw [hf, show z^k/(1-z)^(k+1) = z^k * (1/(1-z)^(k+1)) by ring]
  exact h.mul_left _

lemma S_hasSum {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun t : ℕ => (t:ℝ)^n * Real.exp (-t))
      (∑ k ∈ range (n+1), (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 / (Real.exp 1 - 1)^(k+1)) := by
  set z := Real.exp (-1) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := by rw [hz]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have he : Real.exp 1 * z = 1 := by rw [hz, ← Real.exp_add]; simp
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  have hexp : ∀ t : ℕ, Real.exp (-t) = z^t := fun t => by
    rw [hz, ← Real.exp_nat_mul]; ring_nf
  -- sum over the Newton basis
  have h1 : HasSum (fun t : ℕ => ∑ k ∈ range (n+1),
      (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 * ((t.choose k : ℝ) * z^t))
      (∑ k ∈ range (n+1), (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 * (z^k / (1 - z)^(k+1))) :=
    hasSum_sum (fun k _ => (hasSum_choose_geom k hz0.le hz1).mul_left _)
  have h2 : HasSum (fun t : ℕ => ((t:ℝ)+1)^n * z^(t+1))
      (z * ∑ k ∈ range (n+1), (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 * (z^k / (1 - z)^(k+1))) := by
    have h := h1.mul_left z
    have hf : (fun t : ℕ => z * ∑ k ∈ range (n+1),
        (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 * ((t.choose k : ℝ) * z^t)) =
        fun t : ℕ => ((t:ℝ)+1)^n * z^(t+1) := by
      funext t
      rw [newton n t, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hf] at h; exact h
  rw [← hasSum_nat_add_iff' 1]
  rw [Finset.sum_range_one]
  simp only [Nat.cast_zero, zero_pow (show n ≠ 0 by omega), zero_mul, sub_zero]
  have hf : (fun t : ℕ => (((t+1 : ℕ) : ℝ))^n * Real.exp (-((t+1 : ℕ) : ℝ))) =
      fun t : ℕ => ((t:ℝ)+1)^n * z^(t+1) := by
    funext t; rw [hexp]; push_cast; ring
  have hv : (∑ k ∈ range (n+1), (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 / (Real.exp 1 - 1)^(k+1)) =
      z * ∑ k ∈ range (n+1), (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 * (z^k / (1 - z)^(k+1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    have h1z : 1 - z = z * (Real.exp 1 - 1) := by linarith
    rw [h1z, mul_pow]
    field_simp
    ring
  rw [hf, hv]; exact h2

lemma sum_range_two_mul' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ i ∈ range (2 * N), f i = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma P_eq (n : ℕ) : ((P n : ℝ) : ℂ) = ((1 + 2 * π * I)^(n+1) + (1 - 2 * π * I)^(n+1)) / 2 := by
  set y : ℂ := 2 * π * I with hy
  have hy2 : y^2 = -(((2 * π : ℝ)) : ℂ)^2 := by
    rw [hy]; push_cast; ring_nf; rw [I_sq]; ring
  have e1 : (1 + y)^(n+1) + (1 - y)^(n+1) =
      ∑ i ∈ range (n+2), ((n+1).choose i : ℂ) * y^i * (1 + (-1)^i) := by
    rw [add_comm (1:ℂ) y, sub_eq_add_neg, add_comm (1:ℂ) (-y), add_pow, add_pow, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; simp only [one_pow, mul_one]; rw [neg_pow]; ring
  have e2 : ∑ i ∈ range (n+2), ((n+1).choose i : ℂ) * y^i * (1 + (-1)^i) =
      ∑ i ∈ range (2 * (n+2)), ((n+1).choose i : ℂ) * y^i * (1 + (-1)^i) := by
    apply sum_subset
    · intro i hi; simp at hi ⊢; omega
    · intro i hi hi'; simp at hi hi'
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [e1, e2, sum_range_two_mul']
  simp only [P]
  push_cast
  rw [sum_div]
  apply sum_congr rfl; intro j _
  rw [pow_succ (-1:ℂ) (2*j), pow_mul (-1:ℂ), pow_mul y, hy2]
  simp only [neg_one_sq, one_pow, mul_neg, mul_one]
  rw [neg_pow ((((2 * π : ℝ)) : ℂ)^2), ← pow_mul]
  push_cast
  ring

lemma g_bound {n : ℕ} (hn : 2 ≤ n) (j : ℕ) (ξ : ℝ) (hξ : |ξ| = (j:ℝ) + 2) :
    ‖(n.factorial : ℂ) / (1 + 2 * π * I * ξ)^(n+1)‖ ≤
      n.factorial * ((1 / (4 * π))^(n+1) * (2 / ((j:ℝ) + 2))^3) := by
  obtain ⟨_, h2⟩ := norm_one_add_ge ξ
  rw [hξ] at h2
  have hj : (0:ℝ) < (j:ℝ) + 2 := by positivity
  have hpos : 0 < 2 * π * ((j:ℝ) + 2) := by positivity
  rw [norm_div, norm_pow, Complex.norm_natCast, div_eq_mul_inv]
  gcongr
  have hle : (2 / ((j:ℝ) + 2))^(n+1) ≤ (2 / ((j:ℝ) + 2))^3 := by
    apply pow_le_pow_of_le_one (by positivity) _ (by omega)
    rw [div_le_one hj]; linarith [(j.cast_nonneg : (0:ℝ) ≤ j)]
  calc (‖(1:ℂ) + 2 * π * I * ξ‖^(n+1))⁻¹ ≤ ((2 * π * ((j:ℝ) + 2))^(n+1))⁻¹ := by
        gcongr
    _ = (1 / (4 * π))^(n+1) * (2 / ((j:ℝ) + 2))^(n+1) := by
        rw [← mul_pow, ← inv_pow]; congr 1; field_simp; ring
    _ ≤ (1 / (4 * π))^(n+1) * (2 / ((j:ℝ) + 2))^3 := by gcongr

lemma b_summable : Summable (fun j : ℕ => (2 / ((j:ℝ) + 2))^3) := by
  have h := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))
  have := h.mul_left 8
  refine this.congr (fun j => ?_)
  push_cast; field_simp; ring

lemma b_partial (N : ℕ) : ∑ j ∈ range N, (2 / ((j:ℝ) + 2))^3 ≤ 2 - 4 / (((N:ℝ) + 1) * ((N:ℝ) + 2)) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ]
    have hN : (0:ℝ) ≤ N := N.cast_nonneg
    have key : (2 / ((N:ℝ) + 2))^3 ≤ 4 / (((N:ℝ) + 1) * ((N:ℝ) + 2)) -
        4 / ((((N+1:ℕ):ℝ)) + 1) / ((((N+1:ℕ):ℝ)) + 2) := by
      push_cast
      rw [div_pow, div_div, div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      ring_nf; nlinarith [hN, sq_nonneg (N:ℝ), mul_nonneg hN (sq_nonneg (N:ℝ)),
        mul_nonneg (sq_nonneg (N:ℝ)) (sq_nonneg (N:ℝ)), pow_nonneg hN 3, pow_nonneg hN 4, pow_nonneg hN 5]
    rw [div_div] at key
    linarith

lemma b_tsum : ∑' j : ℕ, (2 / ((j:ℝ) + 2))^3 ≤ 2 := by
  apply Real.tsum_le_of_sum_range_le (fun j => by positivity)
  intro N
  have := b_partial N
  have : 0 ≤ 4 / (((N:ℝ) + 1) * ((N:ℝ) + 2)) := by positivity
  linarith

lemma ratio_le : (1 + 4 * π^2) / (4 * π) ≤ 7 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_gt_three, Real.pi_lt_d2]

theorem OMA.solution : OMA.R_mse_5133875_R1.H1 := by
  intro n hn
  dsimp only
  have hn1 : 1 ≤ n := by omega
  set S : ℝ := ∑' t : ℕ, (t:ℝ)^n * Real.exp (-t) with hSdef
  have he1 : 0 < Real.exp 1 - 1 := by linarith [Real.add_one_lt_exp (x := 1) one_ne_zero]
  set s : ℝ := 1 + 4 * π^2 with hsdef
  have hs0 : 0 < s := by positivity
  have hfac : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  -- the combinatorial identity
  have hQ : Q n = (Real.exp 1 - 1)^(n+1) * (S - n.factorial) := by
    have hS := (S_hasSum hn1).tsum_eq
    rw [← hSdef] at hS
    simp only [Q]
    simp_rw [Dk_eq]
    rw [hS, mul_sub, mul_sum]
    have : ∀ k ∈ range (n+1), (Real.exp 1 - 1)^(n+1) *
        ((fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 / (Real.exp 1 - 1)^(k+1)) =
        (Real.exp 1 - 1)^(n-k) * (fwdDiff (1:ℝ))^[k] (fun r : ℝ => r^n) 1 := by
      intro k hk
      simp at hk
      have hp : (Real.exp 1 - 1)^(n+1) = (Real.exp 1 - 1)^(n-k) * (Real.exp 1 - 1)^(k+1) := by
        rw [← pow_add]; congr 1; omega
      rw [hp]; field_simp
    rw [sum_congr rfl this]; ring
  -- Poisson summation
  have hP := poisson_S hn1
  set g : ℤ → ℂ := fun k => (n.factorial : ℂ) / (1 + 2 * π * I * k)^(n+1) with hg
  set c : ℝ := (1 / (4 * π))^(n+1) with hc
  have gb : ∀ j : ℕ, ‖g ((j:ℤ)+2)‖ ≤ n.factorial * (c * (2 / ((j:ℝ) + 2))^3) := by
    intro j
    have := g_bound hn j ((((j:ℤ)+2 : ℤ)) : ℝ) (by push_cast; exact abs_of_pos (by positivity))
    rw [Complex.ofReal_intCast] at this
    exact this
  have gb' : ∀ j : ℕ, ‖g (-((j:ℤ)+2))‖ ≤ n.factorial * (c * (2 / ((j:ℝ) + 2))^3) := by
    intro j
    have := g_bound hn j (((-((j:ℤ)+2) : ℤ)) : ℝ) (by
      push_cast; rw [abs_neg]; exact abs_of_pos (by positivity))
    rw [Complex.ofReal_intCast] at this
    exact this
  have hbs : Summable (fun j : ℕ => (n.factorial:ℝ) * (c * (2 / ((j:ℝ) + 2))^3)) :=
    (b_summable.mul_left c).mul_left _
  have sp : Summable (fun j : ℕ => g ((j:ℤ)+2)) := Summable.of_norm_bounded hbs gb
  have sn : Summable (fun j : ℕ => g (-((j:ℤ)+2))) := Summable.of_norm_bounded hbs gb'
  have hdec : ∑' k : ℤ, g k = g 0 + g 1 + g (-1) +
      (∑' j : ℕ, g ((j:ℤ)+2) + ∑' j : ℕ, g (-((j:ℤ)+2))) := by
    have e1 : ∀ j : ℕ, (((j+1 : ℕ) : ℤ) + 1) = (j:ℤ) + 2 := fun j => by push_cast; ring
    have s1 : Summable (fun j : ℕ => g ((j:ℤ)+1)) := by
      rw [← summable_nat_add_iff 1]; simp only [e1]; exact sp
    have s2 : Summable (fun j : ℕ => g (-((j:ℤ)+1))) := by
      rw [← summable_nat_add_iff 1]; simp only [e1]; exact sn
    rw [tsum_of_add_one_of_neg_add_one s1 s2,
      tsum_eq_zero_add' (f := fun j : ℕ => g ((j:ℤ)+1)) (by simp only [e1]; exact sp),
      tsum_eq_zero_add' (f := fun j : ℕ => g (-((j:ℤ)+1))) (by simp only [e1]; exact sn)]
    simp only [e1, Nat.cast_zero, zero_add]
    ring
  have hy1 : (1:ℂ) + 2 * π * I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hy2 : (1:ℂ) - 2 * π * I ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this
  have hg0 : g 0 = n.factorial := by simp [hg]
  have hg1 : g 1 + g (-1) = (n.factorial : ℂ) * (2 * ((P n : ℝ) : ℂ)) / ((s : ℝ) : ℂ)^(n+1) := by
    rw [P_eq]
    have hs' : ((s:ℝ):ℂ) = (1 + 2 * π * I) * (1 - 2 * π * I) := by
      rw [hsdef]; push_cast; ring_nf; rw [I_sq]; ring
    simp only [hg, Int.cast_one, Int.cast_neg, mul_one, mul_neg, ← sub_eq_add_neg]
    rw [hs', mul_pow]
    field_simp
    ring
  set R : ℂ := ∑' j : ℕ, g ((j:ℤ)+2) + ∑' j : ℕ, g (-((j:ℤ)+2)) with hRdef
  have hR : (((S - n.factorial - n.factorial * (2 * P n) / s^(n+1)) : ℝ) : ℂ) = R := by
    push_cast
    rw [hP, hdec, hg0]
    linear_combination hg1
  have hRn : ‖R‖ ≤ 2 * n.factorial * (c * ∑' j : ℕ, (2 / ((j:ℝ) + 2))^3) := by
    have np : Summable (fun j : ℕ => ‖g ((j:ℤ)+2)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) gb hbs
    have nn : Summable (fun j : ℕ => ‖g (-((j:ℤ)+2))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) gb' hbs
    have t1 := (norm_tsum_le_tsum_norm np).trans (Summable.tsum_le_tsum gb np hbs)
    have t2 := (norm_tsum_le_tsum_norm nn).trans (Summable.tsum_le_tsum gb' nn hbs)
    rw [tsum_mul_left, tsum_mul_left] at t1 t2
    calc ‖R‖ ≤ ‖∑' j : ℕ, g ((j:ℤ)+2)‖ + ‖∑' j : ℕ, g (-((j:ℤ)+2))‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hkey : Q n / (2 * (n.factorial : ℝ) * (Real.exp 1 - 1)^(n+1) / (1 + 4 * π^2)^(n+1)) - P n
      = (s^(n+1) / (2 * n.factorial)) * (S - n.factorial - n.factorial * (2 * P n) / s^(n+1)) := by
    rw [hQ, ← hsdef]
    field_simp
  rw [hkey, abs_mul, abs_of_pos (by positivity)]
  have habs : |S - n.factorial - n.factorial * (2 * P n) / s^(n+1)| = ‖R‖ := by
    rw [← hR, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  have hB := b_tsum
  have hB0 : 0 ≤ ∑' j : ℕ, (2 / ((j:ℝ) + 2))^3 := tsum_nonneg (fun j => by positivity)
  have hr : s / (4 * π) ≤ 7 / 2 := by rw [hsdef]; exact ratio_le
  calc s^(n+1) / (2 * n.factorial) * ‖R‖
      ≤ s^(n+1) / (2 * n.factorial) * (2 * n.factorial * (c * ∑' j : ℕ, (2 / ((j:ℝ) + 2))^3)) := by
        gcongr
    _ = (s / (4 * π))^(n+1) * ∑' j : ℕ, (2 / ((j:ℝ) + 2))^3 := by
        rw [hc, div_pow, div_pow, one_pow]
        field_simp
    _ ≤ (7/2)^(n+1) * 2 := by gcongr
    _ = 2 * (7/2)^(n+1) := by ring
