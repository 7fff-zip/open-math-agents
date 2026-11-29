import OMAStatements.S_oeis_a116492
import Mathlib

namespace QDist

open Finset Filter MeasureTheory
open scoped Topology Real

noncomputable def g (x : ℝ) : ℝ := Real.log (1 + Real.exp (-x))
noncomputable def κ : ℝ := π ^ 2 / 12

lemma κ_pos : 0 < κ := by unfold κ; positivity

lemma g_cont : Continuous g := by
  unfold g
  exact Continuous.log (by fun_prop) (fun x => by positivity)
lemma g_nonneg (x : ℝ) : 0 ≤ g x := Real.log_nonneg (by have := Real.exp_pos (-x); linarith)
lemma g_le (x : ℝ) : g x ≤ Real.exp (-x) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-x) by positivity)
  unfold g; linarith
lemma g_anti : Antitone g := by
  intro a b h
  unfold g
  exact Real.log_le_log (by positivity) (by
    have := Real.exp_le_exp.2 (neg_le_neg h); linarith)
lemma g_le_log2 (x : ℝ) (hx : 0 ≤ x) : g x ≤ Real.log 2 := by
  have := g_anti hx
  refine this.trans (le_of_eq ?_)
  unfold g; norm_num

lemma exp_int : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Set.Ioi 0) := integrableOn_exp_neg_Ioi 0

lemma g_int : IntegrableOn g (Set.Ioi 0) := by
  refine Integrable.mono' exp_int g_cont.aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (g_nonneg x)]; exact g_le x

lemma alt_sum : HasSum (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) κ := by
  have h2 := hasSum_zeta_two
  have h1 : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).2 h2
    simpa using this
  have hs : Summable (fun m : ℕ => (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := by
    refine Summable.of_norm ?_
    refine h1.summable.congr fun m => ?_
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_of_nonneg (by positivity)]
  -- difference = 2 * even-index part
  have hd : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (π ^ 2 / 6 - ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2) := h1.sub hs.hasSum
  have he : HasSum (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2 - (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2)
      (0 + 1/2 * (π ^ 2 / 6)) := by
    refine HasSum.even_add_odd ?_ ?_
    · have : (fun k : ℕ => 1 / (((2 * k : ℕ) : ℝ) + 1) ^ 2 - (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 2) =
          fun _ => 0 := by
        ext k; rw [pow_mul]; norm_num
      rw [this]; exact hasSum_zero
    · have e : (fun k : ℕ => 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2 -
          (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 2) = fun k : ℕ => 1/2 * (1 / ((k:ℝ) + 1) ^ 2) := by
        ext k
        have hp : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hp]
        have : (k:ℝ) + 1 ≠ 0 := by positivity
        push_cast
        rw [show (2 * (k:ℝ) + 1 + 1) = 2 * ((k:ℝ) + 1) by ring]
        field_simp; norm_num
      rw [e]; exact h1.mul_left (1/2)
  have := hd.unique he
  have hv : ∑' m : ℕ, (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 = κ := by unfold κ; linarith
  rw [← hv]; exact hs.hasSum

lemma g_integral : ∫ x in Set.Ioi (0:ℝ), g x = κ := by
  have hF : ∀ m : ℕ, IntegrableOn (fun x : ℝ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) (Set.Ioi 0) := by
    intro m
    exact ((integrableOn_exp_mul_Ioi (show -((m:ℝ)+1) < 0 by
      have : (0:ℝ) ≤ m := by positivity
      linarith) 0).const_mul _).div_const _
  have hval : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), Real.exp (-((m:ℝ)+1) * x) = 1 / ((m:ℝ) + 1) := by
    intro m
    rw [integral_exp_mul_Ioi (by have : (0:ℝ) ≤ m := by positivity
                                 linarith)]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq]
  have h := hasSum_integral_of_summable_integral_norm hF (by
    have hsum : Summable (fun m : ℕ => 1 / ((m:ℝ) + 1) ^ 2) := by
      have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
      simpa using this.summable
    refine hsum.congr fun m => ?_
    have e : ∀ x : ℝ, ‖(-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)‖ =
        Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) := by
      intro x
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
    simp only [e]
    rw [integral_div, hval]
    field_simp)
  have e1 : ∀ m : ℕ, ∫ x in Set.Ioi (0:ℝ), (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      (-1 : ℝ) ^ m / ((m:ℝ) + 1) ^ 2 := by
    intro m
    rw [integral_div, integral_const_mul, hval]
    field_simp
  simp only [e1] at h
  have e2 : ∫ x in Set.Ioi (0:ℝ), ∑' m : ℕ, (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1) =
      ∫ x in Set.Ioi (0:ℝ), g x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 < x := hx
    have hlt : Real.exp (-x) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    have := Real.hasSum_pow_div_log_of_abs_lt_one (x := -Real.exp (-x)) (by
      rw [abs_neg, abs_of_pos (Real.exp_pos _)]; exact hlt)
    have h3 := this.neg
    rw [neg_neg, sub_neg_eq_add] at h3
    refine HasSum.tsum_eq ?_
    have e3 : (fun m : ℕ => (-1 : ℝ) ^ m * Real.exp (-((m:ℝ)+1) * x) / ((m:ℝ) + 1)) =
        fun m : ℕ => -((-Real.exp (-x)) ^ (m+1) / ((m:ℝ) + 1)) := by
      ext m
      rw [neg_pow (Real.exp (-x)) (m+1), ← Real.exp_nat_mul, pow_succ (-1 : ℝ)]
      push_cast
      rw [show ((m:ℝ)+1) * -x = -((m:ℝ)+1) * x by ring]; ring
    rw [e3]; exact h3
  rw [← e2]
  exact h.unique alt_sum

lemma prod_diff (N : ℕ) (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ ≤ ∑ i ∈ range N, ‖a i - b i‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hpb : ‖∏ i ∈ range N, b i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hb i)
    calc _ = ‖(∏ i ∈ range N, a i - ∏ i ∈ range N, b i) * a N + (∏ i ∈ range N, b i) * (a N - b N)‖ := by
          congr 1; ring
      _ ≤ ‖∏ i ∈ range N, a i - ∏ i ∈ range N, b i‖ * ‖a N‖ + ‖∏ i ∈ range N, b i‖ * ‖a N - b N‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · exact (mul_le_of_le_one_right (norm_nonneg _) (ha N)).trans ih
          · exact mul_le_of_le_one_left (norm_nonneg _) hpb


lemma int_exp (m : ℤ) : ∫ θ in (-π)..π, Complex.exp (Complex.I * m * θ) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (Complex.I * m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * (π : ℝ)) = Complex.exp (Complex.I * m * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [this, sub_self, zero_div]


/-! ### Fermi function -/

noncomputable def P (y : ℝ) : ℝ := 1 / (1 + Real.exp y)
noncomputable def r (y : ℝ) : ℝ := P y * (1 - P y)

lemma P_pos (y : ℝ) : 0 < P y := by unfold P; positivity
lemma P_lt (y : ℝ) : P y < 1 := by
  unfold P; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos y]
lemma P_le (y : ℝ) : P y ≤ Real.exp (-y) := by
  unfold P; rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos y) (by linarith)
lemma r_pos (y : ℝ) : 0 < r y := mul_pos (P_pos y) (by linarith [P_lt y])
lemma r_le (y : ℝ) : r y ≤ P y := mul_le_of_le_one_right (P_pos y).le (by linarith [P_pos y])
lemma P_cont : Continuous P := by
  unfold P; exact continuous_const.div (by fun_prop) (fun y => by positivity)
lemma r_cont : Continuous r := by unfold r; have := P_cont; fun_prop

lemma P_deriv (y : ℝ) : HasDerivAt P (-r y) y := by
  have h := ((Real.hasDerivAt_exp y).const_add 1).inv (by positivity)
  refine (show HasDerivAt P _ y from h.congr_of_eventuallyEq (Eventually.of_forall fun z => by unfold P; rw [one_div]; rfl)).congr_deriv ?_
  unfold r P
  have : 1 + Real.exp y ≠ 0 := by positivity
  field_simp
  ring

lemma g_deriv (y : ℝ) : HasDerivAt g (-P y) y := by
  have h0 : HasDerivAt (fun y : ℝ => 1 + Real.exp (-y)) (Real.exp (-y) * (-1)) y :=
    ((hasDerivAt_neg y).exp).const_add 1
  have h := h0.log (by positivity)
  refine (show HasDerivAt g _ y from h).congr_deriv ?_
  unfold P
  rw [Real.exp_neg]
  have := Real.exp_pos y
  field_simp
  ring

lemma r_deriv (y : ℝ) : HasDerivAt r (-(r y * (1 - 2 * P y))) y := by
  have h := (P_deriv y).mul ((P_deriv y).const_sub 1)
  refine (show HasDerivAt r _ y from h).congr_deriv ?_
  unfold r; ring

lemma r_ge (y : ℝ) (h1 : |y| ≤ 1) : 19/100 ≤ r y := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  have h := abs_le.1 h1
  have a1 : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.2 h.2
  have a2 : Real.exp (-1) ≤ Real.exp y := Real.exp_le_exp.2 h.1
  have a3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos y
  set x := Real.exp y with hx
  have hr : r y = x / (1 + x) ^ 2 := by
    unfold r P; rw [← hx]; field_simp; ring
  rw [hr, le_div_iff₀ (by positivity)]
  have b1 : 1 ≤ x * Real.exp 1 := by
    have := mul_le_mul_of_nonneg_right a2 (Real.exp_pos 1).le
    linarith
  have b2 : (x - Real.exp 1) * (x * Real.exp 1 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith

/-! ### Riemann sums -/

lemma riemann (h β : ℝ → ℝ) (hc : Continuous h) (hβ : ∀ x y, 0 ≤ x → x ≤ y → |h y - h x| ≤ β y - β x)
    (s : ℝ) (hs : 0 < s) (n : ℕ) :
    |∑ i ∈ range n, s * h (s * (i + 1)) - ∫ u in (0:ℝ)..(s * n), h u| ≤ s * (β (s * n) - β 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : ∀ a b, IntervalIntegrable h volume a b := fun a b => hc.intervalIntegrable a b
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (s * n)) (hi (s * n) (s * ((n + 1 : ℕ) : ℝ)))]
    have hle : s * n ≤ s * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have hlen : s * ((n + 1 : ℕ) : ℝ) - s * n = s := by push_cast; ring
    have hb : |s * h (s * (n + 1)) - ∫ u in (s * n)..(s * ((n + 1 : ℕ) : ℝ)), h u| ≤ s * (β (s * ((n + 1 : ℕ) : ℝ)) - β (s * n)) := by
      have e : s * h (s * (n + 1)) = ∫ u in (s * n)..(s * ((n + 1 : ℕ) : ℝ)), h (s * (n + 1)) := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
      rw [e, ← intervalIntegral.integral_sub (by simp) (hi _ _), ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := β (s * ((n + 1 : ℕ) : ℝ)) - β (s * n)) fun u hu => ?_).trans ?_
      · rw [Set.uIoc_of_le hle] at hu
        have h0 : 0 ≤ s * n := by positivity
        have h1 := hβ u (s * ((n + 1 : ℕ) : ℝ)) (by linarith [hu.1]) hu.2
        have h2 := hβ (s * n) u h0 hu.1.le
        have h3 := abs_nonneg (h u - h (s * n))
        rw [Real.norm_eq_abs]
        rw [show s * ((n:ℝ) + 1) = s * ((n + 1 : ℕ) : ℝ) by push_cast; ring]
        linarith
      · rw [hlen, abs_of_pos hs, mul_comm]
    have := abs_le.1 ih
    have := abs_le.1 hb
    rw [abs_le]
    constructor <;> push_cast at * <;> linarith

lemma trapezoid (f f' : ℝ → ℝ) (hf : ∀ u, HasDerivAt f (f' u) u) (hm : Monotone f') (s : ℝ) (hs : 0 < s) (n : ℕ) :
    |∑ i ∈ range n, s * f (s * (i + 1)) + s * (f 0 - f (s * n)) / 2 - ∫ u in (0:ℝ)..(s * n), f u| ≤
      s ^ 2 / 2 * (f' (s * n) - f' 0) := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun u => (hf u).continuousAt
  induction n with
  | zero => simp
  | succ n ih =>
    have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hc.intervalIntegrable a b
    rw [sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (s * n)) (hi (s * n) (s * ((n + 1 : ℕ) : ℝ)))]
    set a := s * (n:ℝ) with ha
    have hb : s * ((n + 1 : ℕ) : ℝ) = a + s := by rw [ha]; push_cast; ring
    have hb' : s * ((n:ℝ) + 1) = a + s := by rw [ha]; ring
    rw [hb, hb']
    have key : ∀ u, a ≤ u → u ≤ a + s → f a + f' a * (u - a) ≤ f u ∧ f u ≤ f a + f' (a+s) * (u - a) := by
      intro u h1 h2
      rcases h1.eq_or_lt with h | h
      · subst h; simp
      · obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope f f' h hc.continuousOn (fun x _ => hf x)
        have hu : 0 < u - a := by linarith
        rw [eq_div_iff hu.ne'] at hc2
        have m1 : f' a ≤ f' c := hm hc1.1.le
        have m2 : f' c ≤ f' (a+s) := hm (by linarith [hc1.2])
        constructor <;> nlinarith
    have hlin : ∀ d : ℝ, ∫ u in a..(a+s), (f a + d * (u - a)) = s * f a + d * (s ^ 2 / 2) := by
      intro d
      rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp), integral_id,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]; ring
    have l1 : s * f a + f' a * (s ^ 2 / 2) ≤ ∫ u in a..(a+s), f u := by
      rw [← hlin]
      exact intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) (hi _ _)
        fun u hu => (key u hu.1 hu.2).1
    have l2 : ∫ u in a..(a+s), f u ≤ s * f a + f' (a+s) * (s ^ 2 / 2) := by
      rw [← hlin]
      exact intervalIntegral.integral_mono_on (by linarith) (hi _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
        fun u hu => (key u hu.1 hu.2).2
    obtain ⟨k1, k2⟩ := key (a+s) (by linarith) le_rfl
    rw [add_sub_cancel_left] at k1 k2
    have := abs_le.1 ih
    rw [abs_le]
    constructor <;> nlinarith

/-! ### the integrals -/

noncomputable def Dd (ℓ x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, g (u - ℓ)

lemma Dd_deriv (ℓ x : ℝ) : HasDerivAt (Dd ℓ) (g (x - ℓ)) x := by
  have hc : Continuous fun u => g (u - ℓ) := g_cont.comp (by fun_prop)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma g_tail (x : ℝ) : κ - Real.exp (-x) ≤ ∫ v in (0:ℝ)..x, g v ∧ (0 ≤ x → ∫ v in (0:ℝ)..x, g v ≤ κ) := by
  have hi : ∀ a, IntegrableOn g (Set.Ioi a) := fun a => by
    refine Integrable.mono' (integrableOn_exp_neg_Ioi a) g_cont.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (g_nonneg x)]; exact g_le x
  have e : (∫ v in (0:ℝ)..x, g v) + ∫ v in Set.Ioi x, g v = κ := by
    rw [← g_integral]
    exact intervalIntegral.integral_interval_add_Ioi (hi 0) (hi x)
  have h1 : ∫ v in Set.Ioi x, g v ≤ Real.exp (-x) := by
    rw [← integral_exp_neg_Ioi x]
    exact setIntegral_mono (hi x) (integrableOn_exp_neg_Ioi x) fun v => g_le v
  have h2 : 0 ≤ ∫ v in Set.Ioi x, g v := setIntegral_nonneg measurableSet_Ioi fun v _ => g_nonneg v
  constructor
  · linarith
  · intro _; linarith

lemma g_neg (v : ℝ) : g (-v) = v + g v := by
  unfold g
  rw [neg_neg]
  have : 1 + Real.exp v = Real.exp v * (1 + Real.exp (-v)) := by
    rw [mul_add, ← Real.exp_add]; simp; ring
  rw [this, Real.log_mul (Real.exp_pos v).ne' (by positivity), Real.log_exp]

lemma Dd_eq (ℓ x : ℝ) : Dd ℓ x = ℓ ^ 2 / 2 + (∫ v in (0:ℝ)..ℓ, g v) + ∫ v in (0:ℝ)..(x - ℓ), g v := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => g_cont.intervalIntegrable a b
  unfold Dd
  rw [intervalIntegral.integral_comp_sub_right g ℓ, zero_sub,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-ℓ) 0) (hi 0 (x - ℓ))]
  congr 1
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := ℓ) g
  rw [neg_zero] at h
  rw [← h]
  simp only [g_neg]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (hi _ _), integral_id]
  ring

lemma Dd_bounds (ℓ x : ℝ) (h0 : 0 ≤ ℓ) (hx : ℓ ≤ x) :
    ℓ ^ 2 / 2 + 2 * κ - Real.exp (-ℓ) - Real.exp (-(x - ℓ)) ≤ Dd ℓ x ∧ Dd ℓ x ≤ ℓ ^ 2 / 2 + 2 * κ := by
  rw [Dd_eq]
  have a := g_tail ℓ
  have b := g_tail (x - ℓ)
  have := a.2 h0
  have := b.2 (by linarith)
  constructor <;> linarith [a.1, b.1]

lemma int_uP (ℓ x : ℝ) : ∫ u in (0:ℝ)..x, u * P (u - ℓ) = Dd ℓ x - x * g (x - ℓ) := by
  have hc : Continuous fun u => u * P (u - ℓ) := by have := P_cont; fun_prop
  have hd : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun u => Dd ℓ u - u * g (u - ℓ)) (u * P (u - ℓ)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => g (u - ℓ)) (-P (u - ℓ)) u := (g_deriv (u - ℓ)).comp_sub_const u ℓ
    refine ((Dd_deriv ℓ u).sub ((hasDerivAt_id u).mul h1)).congr_deriv ?_
    simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [Dd]

lemma int_u2r (ℓ x : ℝ) : ∫ u in (0:ℝ)..x, u ^ 2 * r (u - ℓ) = 2 * Dd ℓ x - 2 * x * g (x - ℓ) - x ^ 2 * P (x - ℓ) := by
  have hc : Continuous fun u => u ^ 2 * r (u - ℓ) := by have := r_cont; fun_prop
  have hd : ∀ u ∈ Set.uIcc 0 x, HasDerivAt (fun u => 2 * (Dd ℓ u - u * g (u - ℓ)) - u ^ 2 * P (u - ℓ)) (u ^ 2 * r (u - ℓ)) u := by
    intro u _
    have h1 : HasDerivAt (fun u => g (u - ℓ)) (-P (u - ℓ)) u := (g_deriv (u - ℓ)).comp_sub_const u ℓ
    have h2 : HasDerivAt (fun u => P (u - ℓ)) (-r (u - ℓ)) u := (P_deriv (u - ℓ)).comp_sub_const u ℓ
    refine ((((Dd_deriv ℓ u).sub ((hasDerivAt_id u).mul h1)).const_mul 2).sub ((hasDerivAt_pow 2 u).mul h2)).congr_deriv ?_
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp [Dd]; ring

lemma mono_of_deriv (β h β' h' : ℝ → ℝ) (hβ : ∀ u, HasDerivAt β (β' u) u) (hh : ∀ u, HasDerivAt h (h' u) u)
    (hle : ∀ u, 0 ≤ u → |h' u| ≤ β' u) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |h y - h x| ≤ β y - β x := by
  have aux : ∀ φ φ' : ℝ → ℝ, (∀ u, HasDerivAt φ (φ' u) u) → (∀ u, 0 ≤ u → 0 ≤ φ' u) → φ x ≤ φ y := by
    intro φ φ' hφ h0
    have : MonotoneOn φ (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hφ u).continuousAt.continuousWithinAt) (fun u _ => (hφ u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hφ u).deriv]; rw [interior_Ici] at hu; exact h0 u (le_of_lt hu))
    exact this hx (hx.trans hxy) hxy
  have h1 := aux (fun u => β u - h u) _ (fun u => (hβ u).sub (hh u)) (fun u hu => by have := abs_le.1 (hle u hu); linarith)
  have h2 := aux (fun u => β u + h u) _ (fun u => (hβ u).add (hh u)) (fun u hu => by have := abs_le.1 (hle u hu); linarith)
  rw [abs_le]; constructor <;> linarith

section sums
variable (ℓ s : ℝ) (hs : 0 < s) (n : ℕ)
include hs

lemma sum_g : |∑ i ∈ range n, g (s * (i + 1) - ℓ) + (g (-ℓ) - g (s * n - ℓ)) / 2 - Dd ℓ (s * n) / s| ≤ s / 2 := by
  have h := trapezoid (fun u => g (u - ℓ)) (fun u => -P (u - ℓ)) (fun u => (g_deriv (u - ℓ)).comp_sub_const u ℓ) ?_ s hs n
  · have e : ∑ i ∈ range n, s * g (s * (i + 1) - ℓ) + s * (g (0 - ℓ) - g (s * n - ℓ)) / 2 - ∫ u in (0:ℝ)..(s * n), g (u - ℓ) =
        s * (∑ i ∈ range n, g (s * (i + 1) - ℓ) + (g (-ℓ) - g (s * n - ℓ)) / 2 - Dd ℓ (s * n) / s) := by
      rw [← mul_sum, zero_sub]; unfold Dd; field_simp
    beta_reduce at h
    rw [e, abs_mul, abs_of_pos hs] at h
    have h3 : s ^ 2 / 2 * (-P (s * n - ℓ) - -P (0 - ℓ)) ≤ s * (s / 2) := by
      have := P_pos (s * n - ℓ)
      have := P_lt (0 - ℓ)
      nlinarith [sq_nonneg s]
    exact le_of_mul_le_mul_left (h.trans h3) hs
  · have : Antitone P := antitone_of_deriv_nonpos (fun y => (P_deriv y).differentiableAt) fun y => by
      rw [(P_deriv y).deriv]; linarith [r_pos y]
    intro a b hab
    exact neg_le_neg (this (by linarith))

lemma sum_P : |s ^ 2 * ∑ i ∈ range n, ((i:ℝ) + 1) * P (s * (i + 1) - ℓ) - (Dd ℓ (s * n) - s * n * g (s * n - ℓ))| ≤
    2 * s * g (-ℓ) := by
  have hU : 0 ≤ s * n := by positivity
  have h := riemann (fun u => u * P (u - ℓ)) (fun u => -(u * P (u - ℓ)) - 2 * g (u - ℓ)) (by have := P_cont; fun_prop)
    (fun x y hx hxy => mono_of_deriv _ _ (fun u => P (u - ℓ) + u * r (u - ℓ)) (fun u => P (u - ℓ) - u * r (u - ℓ))
      (fun u => by
        have h1 : HasDerivAt (fun u => g (u - ℓ)) (-P (u - ℓ)) u := (g_deriv (u - ℓ)).comp_sub_const u ℓ
        have h2 : HasDerivAt (fun u => P (u - ℓ)) (-r (u - ℓ)) u := (P_deriv (u - ℓ)).comp_sub_const u ℓ
        refine (((hasDerivAt_id u).mul h2).neg.sub (h1.const_mul 2)).congr_deriv ?_
        simp; ring)
      (fun u => by
        have h2 : HasDerivAt (fun u => P (u - ℓ)) (-r (u - ℓ)) u := (P_deriv (u - ℓ)).comp_sub_const u ℓ
        refine ((hasDerivAt_id u).mul h2).congr_deriv ?_
        simp; ring)
      (fun u hu => by
        have := P_pos (u - ℓ)
        have := mul_nonneg hu (r_pos (u - ℓ)).le
        rw [abs_le]; constructor <;> linarith) x y hx hxy) s hs n
  rw [int_uP] at h
  have e : ∑ i ∈ range n, s * (s * ((i:ℝ) + 1) * P (s * (i + 1) - ℓ)) = s ^ 2 * ∑ i ∈ range n, ((i:ℝ) + 1) * P (s * (i + 1) - ℓ) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  beta_reduce at h
  rw [e] at h
  refine h.trans ?_
  rw [zero_sub, zero_mul]
  have a1 := mul_nonneg hU (P_pos (s * n - ℓ)).le
  have a2 := g_nonneg (s * n - ℓ)
  have : s * (-(s * n * P (s * n - ℓ)) - 2 * g (s * n - ℓ) - (-0 - 2 * g (-ℓ))) ≤ s * (2 * g (-ℓ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  linarith

lemma sum_r : |s ^ 3 * ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * r (s * (i + 1) - ℓ) -
    (2 * Dd ℓ (s * n) - 2 * (s * n) * g (s * n - ℓ) - (s * n) ^ 2 * P (s * n - ℓ))| ≤ s * (2 * g (-ℓ) + 2 * Dd ℓ (s * n)) := by
  have hU : 0 ≤ s * n := by positivity
  have h := riemann (fun u => u ^ 2 * r (u - ℓ)) (fun u => -((2 * u + u ^ 2) * P (u - ℓ)) - 2 * g (u - ℓ) + 2 * (Dd ℓ u - u * g (u - ℓ)))
    (by have := r_cont; fun_prop)
    (fun x y hx hxy => mono_of_deriv _ _ (fun u => (2 * u + u ^ 2) * r (u - ℓ))
      (fun u => 2 * u * r (u - ℓ) - u ^ 2 * (r (u - ℓ) * (1 - 2 * P (u - ℓ))))
      (fun u => by
        have h1 : HasDerivAt (fun u => g (u - ℓ)) (-P (u - ℓ)) u := (g_deriv (u - ℓ)).comp_sub_const u ℓ
        have h2 : HasDerivAt (fun u => P (u - ℓ)) (-r (u - ℓ)) u := (P_deriv (u - ℓ)).comp_sub_const u ℓ
        have h3 : HasDerivAt (fun u : ℝ => 2 * u + u ^ 2) (2 * 1 + 2 * u) u := by
          refine (((hasDerivAt_id u).const_mul 2).add (hasDerivAt_pow 2 u)).congr_deriv ?_
          simp
        refine (((h3.mul h2).neg.sub (h1.const_mul 2)).add (((Dd_deriv ℓ u).sub ((hasDerivAt_id u).mul h1)).const_mul 2)).congr_deriv ?_
        simp; ring)
      (fun u => by
        have h2 : HasDerivAt (fun u => r (u - ℓ)) (-(r (u - ℓ) * (1 - 2 * P (u - ℓ)))) u := (r_deriv (u - ℓ)).comp_sub_const u ℓ
        refine ((hasDerivAt_pow 2 u).mul h2).congr_deriv ?_
        simp; ring)
      (fun u hu => by
        have a0 := (r_pos (u - ℓ)).le
        have a1 := mul_nonneg hu a0
        have a2 := mul_nonneg (sq_nonneg u) a0
        have a3 := mul_nonneg a2 (P_pos (u - ℓ)).le
        have a4 := mul_nonneg a2 (sub_nonneg.2 (P_lt (u - ℓ)).le)
        rw [abs_le]; constructor <;> nlinarith) x y hx hxy) s hs n
  rw [int_u2r] at h
  have e : ∑ i ∈ range n, s * ((s * ((i:ℝ) + 1)) ^ 2 * r (s * (i + 1) - ℓ)) = s ^ 3 * ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * r (s * (i + 1) - ℓ) := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  beta_reduce at h
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hs.le)
  have a1 := mul_nonneg (by positivity : 0 ≤ 2 * (s * n) + (s * n) ^ 2) (P_pos (s * n - ℓ)).le
  have a2 := g_nonneg (s * n - ℓ)
  have a3 := mul_nonneg hU a2
  have : Dd ℓ 0 = 0 := by simp [Dd]
  rw [this, zero_sub]
  norm_num
  linarith

lemma sum_exp : s * ∑ i ∈ range n, Real.exp (-(s * (i + 1)) / 4) ≤ 4 := by
  have h : ∀ i ∈ range n, s * Real.exp (-(s * (i + 1)) / 4) ≤ 4 * Real.exp (-(s * i) / 4) - 4 * Real.exp (-(s * ((i + 1 : ℕ) : ℝ)) / 4) := by
    intro i _
    have e : Real.exp (-(s * i) / 4) = Real.exp (-(s * (i + 1)) / 4) * Real.exp (s / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have := Real.add_one_le_exp (s / 4)
    have hp := Real.exp_pos (-(s * (i + 1)) / 4)
    rw [e]
    push_cast
    nlinarith
  rw [mul_sum]
  refine (sum_le_sum h).trans ?_
  rw [sum_range_sub' (fun i : ℕ => 4 * Real.exp (-(s * (i:ℝ)) / 4))]
  simp
  positivity

lemma sum_cube (hℓ : 0 ≤ ℓ) : s ^ 4 * ∑ i ∈ range n, ((i:ℝ) + 1) ^ 3 * r (s * (i + 1) - ℓ) ≤
    4 * ℓ * (s ^ 3 * ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * r (s * (i + 1) - ℓ)) + 192 := by
  have hterm : ∀ i ∈ range n, s ^ 4 * (((i:ℝ) + 1) ^ 3 * r (s * (i + 1) - ℓ)) ≤
      4 * ℓ * (s ^ 3 * (((i:ℝ) + 1) ^ 2 * r (s * (i + 1) - ℓ))) + 48 * (s * Real.exp (-(s * (i + 1)) / 4)) := by
    intro i _
    set u := s * ((i:ℝ) + 1) with hu
    have hu0 : 0 < u := by positivity
    have e1 : s ^ 4 * (((i:ℝ) + 1) ^ 3 * r (u - ℓ)) = s * (u ^ 3 * r (u - ℓ)) := by rw [hu]; ring
    have e2 : 4 * ℓ * (s ^ 3 * (((i:ℝ) + 1) ^ 2 * r (u - ℓ))) + 48 * (s * Real.exp (-u / 4)) =
      s * (4 * ℓ * (u ^ 2 * r (u - ℓ)) + 48 * Real.exp (-u / 4)) := by rw [hu]; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have hr := r_pos (u - ℓ)
    by_cases hc : u ≤ 4 * ℓ
    · have : u ^ 3 * r (u - ℓ) ≤ 4 * ℓ * (u ^ 2 * r (u - ℓ)) := by
        calc u ^ 3 * r (u - ℓ) = u * (u ^ 2 * r (u - ℓ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
      have := Real.exp_pos (-u/4)
      linarith
    · have hc' := not_le.1 hc
      have r1 : r (u - ℓ) ≤ Real.exp (-u/4) * Real.exp (-u/2) := by
        refine (r_le _).trans ((P_le _).trans ?_)
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have r2 : u ^ 3 * Real.exp (-u/2) ≤ 48 := by
        have h1 := Real.pow_div_factorial_le_exp (u/2) (by positivity) 3
        have h2 : Real.exp (-u/2) * Real.exp (u/2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
        have h3 : u ^ 3 ≤ 48 * Real.exp (u/2) := by
          norm_num [Nat.factorial] at h1
          rw [div_pow] at h1
          linarith
        calc u ^ 3 * Real.exp (-u/2) ≤ 48 * Real.exp (u/2) * Real.exp (-u/2) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
          _ = 48 * (Real.exp (-u/2) * Real.exp (u/2)) := by ring
          _ = 48 := by rw [h2, mul_one]
      have : u ^ 3 * r (u - ℓ) ≤ 48 * Real.exp (-u/4) := by
        calc u ^ 3 * r (u - ℓ) ≤ u ^ 3 * (Real.exp (-u/4) * Real.exp (-u/2)) := mul_le_mul_of_nonneg_left r1 (by positivity)
          _ = (u ^ 3 * Real.exp (-u/2)) * Real.exp (-u/4) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right r2 (Real.exp_pos _).le
      have : 0 ≤ 4 * ℓ * (u ^ 2 * r (u - ℓ)) := by positivity
      linarith
  have h := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum] at h
  have := sum_exp s hs n
  linarith

end sums

/-! ### one factor -/

lemma factor (p : ℝ) (h0 : 0 < p) (h1 : p < 1) (x : ℝ) :
    ‖(1 + (p:ℂ) * (Complex.exp (Complex.I * x) - 1)) * Complex.exp (-(Complex.I * (p * x : ℝ))) -
      ((Real.exp (-(p * (1 - p) * x ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 3 * (p * (1 - p) * |x| ^ 3) := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hpq : 0 < p * q := by positivity
  set y := p * q * x ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hE : (1 + (p:ℂ) * (Complex.exp (Complex.I * x) - 1)) * Complex.exp (-(Complex.I * (p * x : ℝ))) =
      p * Complex.exp (Complex.I * (q * x : ℝ)) + q * Complex.exp (Complex.I * (-(p * x) : ℝ)) := by
    have e1 : Complex.exp (Complex.I * (q * x : ℝ)) = Complex.exp (Complex.I * x) * Complex.exp (-(Complex.I * (p * x : ℝ))) := by
      rw [← Complex.exp_add]; congr 1; rw [hq]; push_cast; ring
    have e2 : Complex.exp (Complex.I * (-(p * x) : ℝ)) = Complex.exp (-(Complex.I * (p * x : ℝ))) := by
      congr 1; push_cast; ring
    rw [e1, e2, hq]; push_cast; ring
  rw [hE]
  have hR1 : |1 - y - Real.exp (-y)| ≤ y := by
    have a1 := Real.add_one_le_exp (-y)
    have a2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_le]; constructor <;> linarith
  by_cases hx : |x| ≤ 1
  · have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have hy1 : y ≤ 1 := by
      have : p * q ≤ 1 := by nlinarith
      have : x ^ 2 ≤ 1 := by rw [hx2]; exact pow_le_one₀ (abs_nonneg x) hx
      rw [hy]; nlinarith [sq_nonneg x]
    have hR : |1 - y - Real.exp (-y)| ≤ p * q * |x| ^ 3 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
      rw [abs_sub_comm, show Real.exp (-y) - (1 - y) = Real.exp (-y) - 1 - -y by ring]
      refine this.trans ?_
      rw [neg_sq, hy, hx2]
      have b1 : p * q ≤ 1 := by nlinarith
      have b2 : |x| ^ 4 ≤ |x| ^ 3 := pow_le_pow_of_le_one (abs_nonneg x) hx (by norm_num)
      have b3 : 0 ≤ |x| ^ 4 := by positivity
      calc (p * q * |x| ^ 2 / 2) ^ 2 = (p * q) * ((p * q) * |x| ^ 4) / 4 := by ring
        _ ≤ (p * q) * (1 * |x| ^ 3) / 4 := by gcongr
        _ ≤ p * q * |x| ^ 3 := by have : 0 ≤ p * q * |x| ^ 3 := by positivity
                                  linarith
    have tay : ∀ z : ℝ, |z| ≤ 1 → ‖Complex.exp (Complex.I * z) - (1 + Complex.I * z + (Complex.I * z) ^ 2 / 2)‖ ≤ |z| ^ 3 := by
      intro z hz
      have hn : ‖Complex.I * (z:ℂ)‖ = |z| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have := Complex.exp_bound (x := Complex.I * z) (by rw [hn]; exact hz) (n := 3) (by norm_num)
      rw [hn] at this
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      have h3 : 0 ≤ |z| ^ 3 := by positivity
      refine this.trans ?_
      nlinarith
    have t1 := tay (q * x) (by rw [abs_mul, abs_of_pos hq0]; nlinarith [abs_nonneg x])
    have t2 := tay (-(p * x)) (by rw [abs_neg, abs_mul, abs_of_pos h0]; nlinarith [abs_nonneg x])
    rw [abs_mul, abs_of_pos hq0] at t1
    rw [abs_neg, abs_mul, abs_of_pos h0] at t2
    have e : (p:ℂ) * Complex.exp (Complex.I * (q * x : ℝ)) + q * Complex.exp (Complex.I * (-(p * x) : ℝ)) - ((Real.exp (-y) : ℝ) : ℂ) =
        p * (Complex.exp (Complex.I * (q * x : ℝ)) - (1 + Complex.I * (q * x : ℝ) + (Complex.I * (q * x : ℝ)) ^ 2 / 2)) +
        q * (Complex.exp (Complex.I * (-(p * x) : ℝ)) - (1 + Complex.I * (-(p * x) : ℝ) + (Complex.I * (-(p * x) : ℝ)) ^ 2 / 2)) +
        ((1 - y - Real.exp (-y) : ℝ) : ℂ) := by
      rw [hy, hq]
      push_cast
      linear_combination (norm := ring_nf) 0
      rw [Complex.I_sq]; ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg hq0.le, Real.norm_eq_abs]
    have c1 : p * (q * |x|) ^ 3 ≤ p * q * |x| ^ 3 := by
      have : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le (by linarith)
      have h3 : 0 ≤ p * q * |x| ^ 3 := by positivity
      calc p * (q * |x|) ^ 3 = q ^ 2 * (p * q * |x| ^ 3) := by ring
        _ ≤ 1 * (p * q * |x| ^ 3) := mul_le_mul_of_nonneg_right this h3
        _ = _ := one_mul _
    have c2 : q * (p * |x|) ^ 3 ≤ p * q * |x| ^ 3 := by
      have : p ^ 2 ≤ 1 := pow_le_one₀ h0.le (by linarith)
      have h3 : 0 ≤ p * q * |x| ^ 3 := by positivity
      calc q * (p * |x|) ^ 3 = p ^ 2 * (p * q * |x| ^ 3) := by ring
        _ ≤ 1 * (p * q * |x| ^ 3) := mul_le_mul_of_nonneg_right this h3
        _ = _ := one_mul _
    have d1 := mul_le_mul_of_nonneg_left t1 h0.le
    have d2 := mul_le_mul_of_nonneg_left t2 hq0.le
    linarith
  · have hx' := not_le.1 hx
    have e : (p:ℂ) * Complex.exp (Complex.I * (q * x : ℝ)) + q * Complex.exp (Complex.I * (-(p * x) : ℝ)) - ((Real.exp (-y) : ℝ) : ℂ) =
        p * (Complex.exp (Complex.I * (q * x : ℝ)) - 1) + q * (Complex.exp (Complex.I * (-(p * x) : ℝ)) - 1) +
        ((1 - Real.exp (-y) : ℝ) : ℂ) := by
      rw [hq]; push_cast; ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    have t1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := q * x)
    have t2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(p * x))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hq0] at t1
    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos h0] at t2
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le,
      Real.norm_of_nonneg hq0.le, Real.norm_eq_abs]
    have a1 := Real.add_one_le_exp (-y)
    have a2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-y))]
    have d1 := mul_le_mul_of_nonneg_left t1 h0.le
    have d2 := mul_le_mul_of_nonneg_left t2 hq0.le
    have l1 : |x| ≤ |x| ^ 3 := le_self_pow₀ hx'.le (by norm_num)
    have l2 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ hx'.le (by norm_num)
    have m1 := mul_le_mul_of_nonneg_left l1 hpq.le
    have m2 := mul_le_mul_of_nonneg_left l2 hpq.le
    rw [sq_abs] at m2
    have : y = p * q * x ^ 2 / 2 := hy
    have : 0 ≤ p * q * |x| ^ 3 := by positivity
    nlinarith

lemma factor_norm (p : ℝ) (h0 : 0 < p) (h1 : p < 1) (x : ℝ) :
    ‖1 + (p:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ≤ Real.exp (-(p * (1 - p) * (1 - Real.cos x))) := by
  have hsq : ‖1 + (p:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ^ 2 = 1 - 2 * (p * (1 - p)) * (1 - Real.cos x) := by
    have e : 1 + (p:ℂ) * (Complex.exp (Complex.I * x) - 1) = ((1 + p * (Real.cos x - 1) : ℝ) : ℂ) + ((p * Real.sin x : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    linear_combination p ^ 2 * Real.sin_sq_add_cos_sq x
  have h2 := Real.add_one_le_exp (-(2 * (p * (1 - p)) * (1 - Real.cos x)))
  have h3 : Real.exp (-(2 * (p * (1 - p)) * (1 - Real.cos x))) = Real.exp (-(p * (1 - p) * (1 - Real.cos x))) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [hsq, ← h3]; linarith


/-! ### Thue-Morse signs -/

open scoped Classical in
noncomputable def eps (k : ℕ) : ℝ := if Odd ((Nat.digits 2 k).sum) then -1 else 1

lemma dig_even (j : ℕ) : (Nat.digits 2 (2 * j)).sum = (Nat.digits 2 j).sum := by
  rcases j.eq_zero_or_pos with h | h
  · subst h; rfl
  · have := Nat.digits_add 2 (by norm_num) 0 j (by norm_num) (Or.inr h.ne')
    rw [zero_add] at this
    rw [this]; simp
lemma dig_odd (j : ℕ) : (Nat.digits 2 (2 * j + 1)).sum = (Nat.digits 2 j).sum + 1 := by
  have := Nat.digits_add 2 (by norm_num) 1 j (by norm_num) (Or.inl one_ne_zero)
  rw [add_comm 1] at this
  rw [this]; simp [add_comm]

lemma eps_even (j : ℕ) : eps (2 * j) = eps j := by unfold eps; rw [dig_even]
lemma eps_odd (j : ℕ) : eps (2 * j + 1) = -eps j := by
  unfold eps
  have e : Odd (Nat.digits 2 (2 * j + 1)).sum ↔ ¬ Odd (Nat.digits 2 j).sum := by rw [dig_odd, Nat.odd_add_one]
  by_cases h : Odd (Nat.digits 2 j).sum
  · rw [if_neg (fun h2 => e.1 h2 h), if_pos h]; norm_num
  · rw [if_pos (e.2 h), if_neg h]
lemma eps_abs (j : ℕ) : |eps j| = 1 := by unfold eps; split_ifs <;> simp
lemma eps_zero : eps 0 = 1 := by simp [eps]

lemma tm1 (h : ℕ → ℝ) (m : ℕ) : ∑ k ∈ range (2 * m), eps k * h k = ∑ j ∈ range m, eps j * (h (2*j) - h (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ, eps_even, eps_odd]; ring

lemma tm_abs (a : ℕ → ℝ) (m : ℕ) : |∑ j ∈ range m, eps j * a j| ≤ ∑ j ∈ range m, |a j| := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  rw [abs_mul, eps_abs, one_mul]

lemma tm_first (H β : ℝ → ℝ) (hβ : ∀ x y, 0 ≤ x → x ≤ y → |H y - H x| ≤ β y - β x) (s : ℝ) (hs : 0 < s) (m : ℕ) :
    |∑ k ∈ range (2 * m), eps k * H (s * k)| ≤ β (s * (2 * m : ℕ)) - β 0 := by
  rw [tm1]
  refine (tm_abs _ m).trans ?_
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have m1 : s * ((2*m : ℕ):ℝ) ≤ s * ((2*m+1 : ℕ):ℝ) := mul_le_mul_of_nonneg_left (by push_cast; linarith) hs.le
    have m2 : s * ((2*m+1 : ℕ):ℝ) ≤ s * ((2*(m+1) : ℕ):ℝ) := mul_le_mul_of_nonneg_left (by push_cast; linarith) hs.le
    have h1 := hβ (s * ((2*m : ℕ):ℝ)) (s * ((2*m+1 : ℕ):ℝ)) (by positivity) m1
    have h2 := (abs_nonneg _).trans (hβ (s * ((2*m+1 : ℕ):ℝ)) (s * ((2*(m+1) : ℕ):ℝ)) (by positivity) m2)
    rw [abs_sub_comm] at h1
    linarith

lemma P_anti : Antitone P := antitone_of_deriv_nonpos (fun y => (P_deriv y).differentiableAt) fun y => by
  rw [(P_deriv y).deriv]; linarith [r_pos y]

lemma g_mvt (x y : ℝ) (h : x < y) : ∃ c, x ≤ c ∧ c ≤ y ∧ g x - g y = P c * (y - x) := by
  obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope g (fun y => -P y) h g_cont.continuousOn (fun x _ => g_deriv x)
  refine ⟨c, hc.1.le, hc.2.le, ?_⟩
  rw [eq_div_iff (by linarith)] at h2
  linarith

lemma tm_g (s : ℝ) (hs : 0 < s) (m : ℕ) : |∑ k ∈ range (2 * (2 * m)), eps k * g (s * k)| ≤ s := by
  rw [tm1 (fun k => g (s * k)), tm1]
  refine (tm_abs _ m).trans ?_
  have key : ∀ i : ℕ, |(g (s * ((2*(2*i) : ℕ):ℝ)) - g (s * ((2*(2*i)+1 : ℕ):ℝ))) - (g (s * ((2*(2*i+1) : ℕ):ℝ)) - g (s * ((2*(2*i+1)+1 : ℕ):ℝ)))| ≤
      s * P (s * ((4*i : ℕ):ℝ)) - s * P (s * ((4*(i+1) : ℕ):ℝ)) := by
    intro i
    obtain ⟨c, c1, c2, hc⟩ := g_mvt (s * ((2*(2*i) : ℕ):ℝ)) (s * ((2*(2*i)+1 : ℕ):ℝ)) (by push_cast; nlinarith)
    obtain ⟨d, d1, d2, hd⟩ := g_mvt (s * ((2*(2*i+1) : ℕ):ℝ)) (s * ((2*(2*i+1)+1 : ℕ):ℝ)) (by push_cast; nlinarith)
    rw [hc, hd]
    push_cast at c1 c2 d1 d2 ⊢
    have e1 : s * (2 * (2 * (i:ℝ)) + 1) - s * (2 * (2 * (i:ℝ))) = s := by ring
    have e2 : s * (2 * (2 * (i:ℝ) + 1) + 1) - s * (2 * (2 * (i:ℝ) + 1)) = s := by ring
    rw [e1, e2, ← sub_mul, abs_mul, abs_of_pos hs]
    have p1 : P c ≤ P (s * (4 * i)) := P_anti (by linarith)
    have p2 : P (s * (4 * (i + 1))) ≤ P d := P_anti (by nlinarith)
    have p3 : P d ≤ P c := P_anti (by nlinarith)
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [sum_range_sub' (fun i : ℕ => s * P (s * ((4*i : ℕ):ℝ)))]
  have := P_lt (s * ((4*0 : ℕ):ℝ))
  have := P_pos (s * ((4*m : ℕ):ℝ))
  nlinarith

/-! ### parameters -/

noncomputable def ss (n : ℕ) : ℝ := Real.sqrt (κ / (2 * n))
def NN (n : ℕ) : ℕ := 4 * n + 3
open scoped Classical in
noncomputable def od (i : ℕ) : ℝ := if Odd ((Nat.digits 2 (i+1)).sum) then 1 else 0
noncomputable def pk (n i : ℕ) : ℝ := P (ss n * (i + 1))
noncomputable def rk (n i : ℕ) : ℝ := od i * r (ss n * (i + 1))
noncomputable def τ (n : ℕ) : ℝ := Real.sqrt (ss n ^ 3 / κ)
noncomputable def mu (n : ℕ) : ℝ := ∑ i ∈ range (NN n), od i * (((i:ℝ) + 1) * pk n i)
noncomputable def V (n : ℕ) : ℝ := ∑ i ∈ range (NN n), ((i:ℝ) + 1) ^ 2 * rk n i
noncomputable def S3 (n : ℕ) : ℝ := ∑ i ∈ range (NN n), ((i:ℝ) + 1) ^ 3 * rk n i
noncomputable def lZ (n : ℕ) : ℝ := ∑ i ∈ range (NN n), od i * g (ss n * (i + 1))

lemma od_eq (i : ℕ) : od i = (1 - eps (i+1)) / 2 := by unfold od eps; split_ifs <;> norm_num
lemma od_bd (i : ℕ) : 0 ≤ od i ∧ od i ≤ 1 := by unfold od; split_ifs <;> norm_num

/-- odious sums: half the full sum minus half the signed sum -/
lemma od_sum (n : ℕ) (H : ℝ → ℝ) (s : ℝ) : ∑ i ∈ range (NN n), od i * H (s * (i + 1)) =
    1/2 * ∑ i ∈ range (NN n), H (s * (i + 1)) - 1/2 * (∑ k ∈ range (2 * (2 * (n+1))), eps k * H (s * k)) + 1/2 * H 0 := by
  have e : 2 * (2 * (n+1)) = NN n + 1 := by unfold NN; ring
  rw [e, sum_range_succ', eps_zero]
  have : ∀ i ∈ range (NN n), od i * H (s * (i + 1)) = 1/2 * H (s * (i + 1)) - 1/2 * (eps (i+1) * H (s * ((i+1 : ℕ):ℝ))) := by
    intro i _; rw [od_eq]; push_cast; ring
  rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]
  simp; ring

lemma κ_bd : 82/100 ≤ κ ∧ κ ≤ 83/100 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold κ
  constructor <;> nlinarith

lemma log2_bd : g 0 = Real.log 2 ∧ Real.log 2 ≤ 7/10 ∧ 0 < Real.log 2 := by
  refine ⟨by unfold g; norm_num, by linarith [Real.log_two_lt_d9], Real.log_pos (by norm_num)⟩

section good
variable {n : ℕ} (hn : 100 ≤ n)
include hn

lemma n_pos : (100:ℝ) ≤ n := by exact_mod_cast hn
lemma s_sq : ss n ^ 2 = κ / (2 * n) := Real.sq_sqrt (by have := κ_pos; have := n_pos hn; positivity)
lemma s_pos : 0 < ss n := Real.sqrt_pos.2 (by have := κ_pos; have := n_pos hn; positivity)
lemma s_sq_n : ss n ^ 2 * n = κ / 2 := by rw [s_sq hn]; have := n_pos hn; field_simp
lemma s_le : ss n ≤ 1 / 15 := by
  have h := s_sq_n hn
  have h0 := n_pos hn
  have hk := κ_bd
  refine le_of_sq_le_sq ?_ (by norm_num)
  by_contra hc
  have := not_le.1 hc
  nlinarith
lemma inv_n_le : 1 / (n:ℝ) ≤ 5/2 * ss n ^ 2 := by
  have h0 := n_pos hn
  rw [div_le_iff₀ (by linarith)]
  have := s_sq_n hn
  have := κ_bd
  nlinarith

omit hn in
noncomputable def Uu (n : ℕ) : ℝ := ss n * (NN n : ℕ)

lemma U_sq : 3 * (n:ℝ) ≤ Uu n ^ 2 := by
  unfold Uu NN
  have h0 := n_pos hn
  have h1 := s_sq_n hn
  have hk := κ_bd
  rw [mul_pow, s_sq hn]
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith
lemma U_pos : 1 ≤ Uu n := by
  have := U_sq hn
  have h0 := n_pos hn
  have hs := s_pos hn
  have : 0 ≤ Uu n := by unfold Uu; positivity
  nlinarith

lemma U_exp : Uu n ^ 2 * Real.exp (-Uu n) ≤ 8 / n := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have h1 := Real.pow_div_factorial_le_exp (Uu n) (by linarith) 4
  have h2 : Real.exp (-Uu n) * Real.exp (Uu n) = 1 := by rw [← Real.exp_add]; simp
  norm_num [Nat.factorial] at h1
  have hE := Real.exp_pos (-Uu n)
  rw [le_div_iff₀ (by linarith)]
  have h3 : Uu n ^ 4 * Real.exp (-Uu n) ≤ 24 := by nlinarith
  have h4 := U_sq hn
  have : Uu n ^ 2 * Real.exp (-Uu n) * (3 * n) ≤ Uu n ^ 4 * Real.exp (-Uu n) := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ Uu n ^ 2 * Real.exp (-Uu n))
    nlinarith
  linarith

/-- all tail quantities are `≤ 20 s^2` -/
lemma tails : (0 ≤ Uu n * g (Uu n) ∧ Uu n * g (Uu n) ≤ 20 * ss n ^ 2) ∧ (0 ≤ Uu n ^ 2 * P (Uu n) ∧ Uu n ^ 2 * P (Uu n) ≤ 20 * ss n ^ 2) ∧
    (κ - 20 * ss n ^ 2 ≤ Dd 0 (Uu n) ∧ Dd 0 (Uu n) ≤ κ) ∧ (0 ≤ g (Uu n) ∧ g (Uu n) ≤ 20 * ss n ^ 2) := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have hE := Real.exp_pos (-Uu n)
  have h1 := U_exp hn
  have h2 := inv_n_le hn
  have h3 : (8:ℝ) / n = 8 * (1 / n) := by ring
  have h4 : Uu n ^ 2 * Real.exp (-Uu n) ≤ 20 * ss n ^ 2 := by linarith
  have h5 : Real.exp (-Uu n) ≤ Uu n ^ 2 * Real.exp (-Uu n) := le_mul_of_one_le_left hE.le (one_le_pow₀ hU)
  have h6 : Uu n * Real.exp (-Uu n) ≤ Uu n ^ 2 * Real.exp (-Uu n) := mul_le_mul_of_nonneg_right (by nlinarith) hE.le
  have hD : Dd 0 (Uu n) = ∫ v in (0:ℝ)..(Uu n), g v := by unfold Dd; simp
  have ht := g_tail (Uu n)
  refine ⟨⟨mul_nonneg (by linarith) (g_nonneg _), ?_⟩, ⟨mul_nonneg (sq_nonneg _) (P_pos _).le, ?_⟩, ⟨?_, ?_⟩, g_nonneg _, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (g_le _) (by linarith)).trans (h6.trans h4)
  · exact (mul_le_mul_of_nonneg_left (P_le _) (sq_nonneg _)).trans h4
  · rw [hD]; linarith [ht.1]
  · rw [hD]; exact ht.2 (by linarith)
  · exact (g_le _).trans (h5.trans h4)

lemma lZ_bd : |lZ n - (κ / (2 * ss n) + Real.log 2 / 4)| ≤ 30 * ss n := by
  have hs := s_pos hn
  have h := sum_g 0 (ss n) hs (NN n)
  obtain ⟨_, _, ⟨d1, d2⟩, t1, t2⟩ := tails hn
  obtain ⟨l1, l2, l3⟩ := log2_bd
  simp only [sub_zero, neg_zero] at h
  have hU : ss n * (NN n : ℕ) = Uu n := rfl
  rw [hU, l1] at h
  have hE := tm_g (ss n) hs (n+1)
  have hsum : lZ n = 1/2 * ∑ i ∈ range (NN n), g (ss n * (i + 1)) - 1/2 * (∑ k ∈ range (2 * (2 * (n+1))), eps k * g (ss n * k)) + 1/2 * g 0 := od_sum n g (ss n)
  rw [hsum, l1]
  have e1 : Dd 0 (Uu n) / ss n ≤ κ / ss n := div_le_div_of_nonneg_right d2 hs.le
  have e2 : κ / ss n - 20 * ss n ≤ Dd 0 (Uu n) / ss n := by
    rw [le_div_iff₀ hs, sub_mul, div_mul_cancel₀ _ hs.ne']; nlinarith
  have e3 : κ / (2 * ss n) = 1/2 * (κ / ss n) := by field_simp
  have hsl := s_le hn
  have : 20 * ss n ^ 2 ≤ 2 * ss n := by nlinarith
  rw [e3]
  have a1 := abs_le.1 h
  have a2 := abs_le.1 hE
  rw [abs_le]
  constructor <;> linarith

lemma mu_bd : |mu n - n| ≤ 10 / ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have h := sum_P 0 (ss n) hs (NN n)
  obtain ⟨⟨u1, u2⟩, _, ⟨d1, d2⟩, _, _⟩ := tails hn
  obtain ⟨l1, l2, l3⟩ := log2_bd
  simp only [sub_zero, neg_zero] at h
  have hU : ss n * (NN n : ℕ) = Uu n := rfl
  rw [hU, l1] at h
  have hE := tm_first (fun u => u * P u) (fun u => -(u * P u) - 2 * g u)
    (fun x y hx hxy => mono_of_deriv _ _ (fun u => P u + u * r u) (fun u => P u - u * r u)
      (fun u => by
        refine (((hasDerivAt_id u).mul (P_deriv u)).neg.sub ((g_deriv u).const_mul 2)).congr_deriv ?_
        simp; ring)
      (fun u => by
        refine ((hasDerivAt_id u).mul (P_deriv u)).congr_deriv ?_
        simp; ring)
      (fun u hu => by
        have := P_pos u
        have := mul_nonneg hu (r_pos u).le
        rw [abs_le]; constructor <;> linarith) x y hx hxy) (ss n) hs (2 * (n+1))
  have hE' : |∑ k ∈ range (2 * (2 * (n+1))), eps k * (ss n * k * P (ss n * k))| ≤ 2 := by
    refine hE.trans ?_
    rw [zero_mul, l1]
    have : 0 ≤ ss n * ((2 * (2 * (n+1)) : ℕ):ℝ) * P (ss n * ((2 * (2 * (n+1)) : ℕ):ℝ)) := mul_nonneg (by positivity) (P_pos _).le
    have := g_nonneg (ss n * ((2 * (2 * (n+1)) : ℕ):ℝ))
    linarith
  have hsum := od_sum n (fun u => u * P u) (ss n)
  beta_reduce at hsum
  have hmu : ss n * mu n = ∑ i ∈ range (NN n), od i * (ss n * (i + 1) * P (ss n * (i + 1))) := by
    unfold mu pk
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hA : ss n ^ 2 * ∑ i ∈ range (NN n), ((i:ℝ) + 1) * P (ss n * (i + 1)) = ss n * ∑ i ∈ range (NN n), ss n * (i + 1) * P (ss n * (i + 1)) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hA] at h
  rw [zero_mul, mul_zero, add_zero, ← hmu] at hsum
  have h5 := s_sq_n hn
  set A := ∑ i ∈ range (NN n), ss n * (i + 1) * P (ss n * (i + 1)) with hAd
  set E := ∑ k ∈ range (2 * (2 * (n+1))), eps k * (ss n * k * P (ss n * k)) with hEd
  have hss : 20 * ss n ^ 2 ≤ 2 * ss n := by nlinarith
  have key : |ss n * (ss n * (mu n - n))| ≤ ss n * 10 := by
    have e : ss n * (ss n * (mu n - n)) = 1/2 * (ss n * A) - 1/2 * (ss n * E) - κ / 2 := by
      rw [← h5]; rw [mul_sub, hsum]; ring
    rw [e]
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hE'
    have a3 : -(2 * ss n) ≤ ss n * E := by nlinarith
    have a4 : ss n * E ≤ 2 * ss n := by nlinarith
    have a5 : 2 * ss n * Real.log 2 ≤ 2 * ss n := by nlinarith
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2]
  rw [abs_mul, abs_of_pos hs] at key
  have key2 := le_of_mul_le_mul_left key hs
  rw [abs_mul, abs_of_pos hs] at key2
  rw [le_div_iff₀ hs]; linarith

lemma V_bd : |ss n ^ 3 * V n / κ - 1| ≤ 20 * ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have hk := κ_bd
  have h := sum_r 0 (ss n) hs (NN n)
  obtain ⟨⟨u1, u2⟩, ⟨w1, w2⟩, ⟨d1, d2⟩, _, _⟩ := tails hn
  obtain ⟨l1, l2, l3⟩ := log2_bd
  simp only [sub_zero, neg_zero] at h
  have hU : ss n * (NN n : ℕ) = Uu n := rfl
  rw [hU, l1] at h
  have hE := tm_first (fun u => u ^ 2 * r u) (fun u => -((2 * u + u ^ 2) * P u) - 2 * g u + 2 * (Dd 0 u - u * g u))
    (fun x y hx hxy => mono_of_deriv _ _ (fun u => (2 * u + u ^ 2) * r u)
      (fun u => 2 * u * r u - u ^ 2 * (r u * (1 - 2 * P u)))
      (fun u => by
        have hD : HasDerivAt (Dd 0) (g u) u := by have := Dd_deriv 0 u; rwa [sub_zero] at this
        have h3 : HasDerivAt (fun u : ℝ => 2 * u + u ^ 2) (2 * 1 + 2 * u) u := by
          refine (((hasDerivAt_id u).const_mul 2).add (hasDerivAt_pow 2 u)).congr_deriv ?_
          simp
        refine (((h3.mul (P_deriv u)).neg.sub ((g_deriv u).const_mul 2)).add ((hD.sub ((hasDerivAt_id u).mul (g_deriv u))).const_mul 2)).congr_deriv ?_
        simp; ring)
      (fun u => by
        refine ((hasDerivAt_pow 2 u).mul (r_deriv u)).congr_deriv ?_
        simp; ring)
      (fun u hu => by
        have a0 := (r_pos u).le
        have a1 := mul_nonneg hu a0
        have a2 := mul_nonneg (sq_nonneg u) a0
        have a3 := mul_nonneg a2 (P_pos u).le
        have a4 := mul_nonneg a2 (sub_nonneg.2 (P_lt u).le)
        rw [abs_le]; constructor <;> nlinarith) x y hx hxy) (ss n) hs (2 * (n+1))
  have hE' : |∑ k ∈ range (2 * (2 * (n+1))), eps k * ((ss n * k) ^ 2 * r (ss n * k))| ≤ 4 := by
    refine hE.trans ?_
    set w := ss n * ((2 * (2 * (n+1)) : ℕ):ℝ) with hw
    have hw0 : 0 ≤ w := by positivity
    have q1 : 0 ≤ (2 * w + w ^ 2) * P w := mul_nonneg (by positivity) (P_pos _).le
    have q2 := g_nonneg w
    have q3 : 0 ≤ w * g w := mul_nonneg hw0 q2
    have q4 : Dd 0 w ≤ κ := by
      have : Dd 0 w = ∫ v in (0:ℝ)..w, g v := by unfold Dd; simp
      rw [this]; exact (g_tail w).2 hw0
    have q5 : Dd 0 0 = 0 := by simp [Dd]
    rw [q5, l1]
    norm_num
    linarith
  have hsum := od_sum n (fun u => u ^ 2 * r u) (ss n)
  beta_reduce at hsum
  have hV : ss n ^ 2 * V n = ∑ i ∈ range (NN n), od i * ((ss n * (i + 1)) ^ 2 * r (ss n * (i + 1))) := by
    unfold V rk
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have hA : ss n ^ 3 * ∑ i ∈ range (NN n), ((i:ℝ) + 1) ^ 2 * r (ss n * (i + 1)) = ss n * ∑ i ∈ range (NN n), (ss n * (i + 1)) ^ 2 * r (ss n * (i + 1)) := by
    rw [mul_sum, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [hA] at h
  have z2 : ((0:ℝ) ^ 2 * r 0) = 0 := by ring
  rw [z2, mul_zero, add_zero, ← hV] at hsum
  set A := ∑ i ∈ range (NN n), (ss n * (i + 1)) ^ 2 * r (ss n * (i + 1)) with hAd
  set E := ∑ k ∈ range (2 * (2 * (n+1))), eps k * ((ss n * k) ^ 2 * r (ss n * k)) with hEd
  have hss : 20 * ss n ^ 2 ≤ 2 * ss n := by nlinarith only [hs, hsl]
  have hb : ss n * (2 * Real.log 2 + 2 * Dd 0 (Uu n)) ≤ ss n * 4 := mul_le_mul_of_nonneg_left (by linarith only [l2, d2, hk.2]) hs.le
  have key : |ss n ^ 3 * V n - κ| ≤ 12 * ss n := by
    have e : ss n ^ 3 * V n = 1/2 * (ss n * A) - 1/2 * (ss n * E) := by
      rw [show ss n ^ 3 * V n = ss n * (ss n ^ 2 * V n) by ring, hsum]; ring
    rw [e]
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hE'
    have a3 : -(4 * ss n) ≤ ss n * E := by nlinarith only [a2.1, hs]
    have a4 : ss n * E ≤ 4 * ss n := by nlinarith only [a2.2, hs]
    obtain ⟨a11, a12⟩ := a1
    rw [abs_le]
    constructor
    · linarith only [a11, a12, a3, a4, u1, u2, w1, w2, d1, d2, hss, hb, hs]
    · linarith only [a11, a12, a3, a4, u1, u2, w1, w2, d1, d2, hss, hb, hs]
  have hκ := κ_pos
  rw [show ss n ^ 3 * V n / κ - 1 = (ss n ^ 3 * V n - κ) / κ by rw [sub_div, div_self hκ.ne'], abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
  refine key.trans ?_
  have : ss n * (82/100) ≤ ss n * κ := mul_le_mul_of_nonneg_left hk.1 hs.le
  linarith only [this, hs]

lemma S3_nonneg : 0 ≤ S3 n := sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_nonneg (od_bd i).1 (r_pos _).le)

lemma S3_bd : ss n ^ 4 * S3 n ≤ 192 := by
  have hs := s_pos hn
  have h := sum_cube 0 (ss n) hs (NN n) le_rfl
  simp only [sub_zero, mul_zero, zero_mul, zero_add] at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact mul_le_of_le_one_left (r_pos _).le (od_bd i).2

lemma tau_sq : τ n ^ 2 = ss n ^ 3 / κ := Real.sq_sqrt (div_nonneg (pow_nonneg (s_pos hn).le 3) κ_pos.le)
lemma tau_pos : 0 < τ n := Real.sqrt_pos.2 (div_pos (pow_pos (s_pos hn) 3) κ_pos)

lemma mu_tau : ((mu n - n) * τ n) ^ 2 ≤ 200 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h2 : (mu n - n) ^ 2 ≤ (10 / ss n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mu_bd hn) 2
  rw [mul_pow, tau_sq hn]
  calc (mu n - n) ^ 2 * (ss n ^ 3 / κ) ≤ (10 / ss n) ^ 2 * (ss n ^ 3 / κ) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 100 * ss n / κ := by field_simp; norm_num
    _ ≤ 200 * ss n := by rw [div_le_iff₀ hκ]; nlinarith

lemma S3_tau : (S3 n * τ n ^ 3) ^ 2 ≤ 100000 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h1 : S3 n ≤ 192 / ss n ^ 4 := by
    rw [le_div_iff₀ (by positivity)]; linarith [S3_bd hn]
  have h2 : S3 n ^ 2 ≤ (192 / ss n ^ 4) ^ 2 := pow_le_pow_left₀ (S3_nonneg hn) h1 2
  have hκ3 : (1:ℝ)/2 ≤ κ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82/100) hk.1 3
    norm_num at this ⊢; linarith
  calc (S3 n * τ n ^ 3) ^ 2 = S3 n ^ 2 * (τ n ^ 2) ^ 3 := by ring
    _ ≤ (192 / ss n ^ 4) ^ 2 * (ss n ^ 3 / κ) ^ 3 := by rw [tau_sq hn]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 36864 * ss n / κ ^ 3 := by field_simp; norm_num
    _ ≤ 100000 * ss n := by rw [div_le_iff₀ (by positivity)]; nlinarith

end good

lemma s_tendsto : Tendsto ss atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => κ / 2 * (1 / (n:ℝ))) atTop (𝓝 (κ / 2 * 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_mul _
  have := (Real.continuous_sqrt.tendsto _).comp h
  rw [mul_zero, Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  unfold ss
  congr 1
  rw [mul_one_div, div_div]

lemma of_sq_le (f : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, f n ^ 2 ≤ C * ss n) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.sqrt (C * ss n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (s_tendsto.const_mul C)
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h] with n hn
  exact Real.abs_le_sqrt hn

lemma good_ev : ∀ᶠ n : ℕ in atTop, 100 ≤ n := eventually_ge_atTop 100

lemma Vtau_lim : Tendsto (fun n => V n * τ n ^ 2) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := s_tendsto.const_mul 20
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [good_ev] with n hn
  rw [tau_sq hn, Real.norm_eq_abs, show V n * (ss n ^ 3 / κ) = ss n ^ 3 * V n / κ by ring]
  exact V_bd hn

/-! ### the characteristic function -/

open scoped Classical in
noncomputable def ff (n i : ℕ) (θ : ℝ) : ℂ :=
  if Odd ((Nat.digits 2 (i+1)).sum) then 1 + (pk n i : ℂ) * (Complex.exp (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) - 1) else 1
noncomputable def Φ (n : ℕ) (θ : ℝ) : ℂ := ∏ i ∈ range (NN n), ff n i θ
noncomputable def Ψ (n : ℕ) (t : ℝ) : ℂ := Φ n (τ n * t) * Complex.exp (-(Complex.I * (n * (τ n * t) : ℝ)))

lemma ff_cont (n i : ℕ) : Continuous (ff n i) := by unfold ff; split_ifs <;> fun_prop
lemma Φ_cont (n : ℕ) : Continuous (Φ n) := by unfold Φ; exact continuous_finsetProd _ fun i _ => ff_cont n i
lemma Ψ_cont (n : ℕ) : Continuous (Ψ n) := by unfold Ψ; have := Φ_cont n; fun_prop

lemma ff_factor (n i : ℕ) (x θ : ℝ) (hx : x = ((i:ℝ) + 1) * θ) : ‖ff n i θ * Complex.exp (-(Complex.I * (od i * (pk n i * x) : ℝ))) -
      ((Real.exp (-(rk n i * x ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 3 * (rk n i * |x| ^ 3) := by
  subst hx
  unfold ff rk od
  by_cases h : Odd ((Nat.digits 2 (i+1)).sum)
  · simp only [h, if_true, one_mul]
    exact factor (pk n i) (P_pos _) (P_lt _) _
  · simp only [h, if_false, zero_mul, zero_div, neg_zero, Real.exp_zero]
    simp

lemma ff_norm (n i : ℕ) (θ : ℝ) : ‖ff n i θ‖ ≤ Real.exp (-(rk n i * (1 - Real.cos (((i:ℝ) + 1) * θ)))) := by
  unfold ff rk od
  by_cases h : Odd ((Nat.digits 2 (i+1)).sum)
  · simp only [h, if_true, one_mul]
    exact factor_norm (pk n i) (P_pos _) (P_lt _) _
  · simp only [h, if_false, zero_mul, neg_zero, Real.exp_zero]
    simp

lemma rk_nonneg (n i : ℕ) : 0 ≤ rk n i := mul_nonneg (od_bd i).1 (r_pos _).le

lemma clt (t : ℝ) : Tendsto (fun n => Ψ n t) atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
  set A : ℕ → ℂ := fun n => ∏ i ∈ range (NN n), (ff n i (τ n * t) *
      Complex.exp (-(Complex.I * (od i * (pk n i * (((i:ℝ) + 1) * (τ n * t))) : ℝ)))) with hA
  set Bb : ℕ → ℂ := fun n => ∏ i ∈ range (NN n), ((Real.exp (-(rk n i * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ) with hB
  have hBe : ∀ n, Bb n = ((Real.exp (-(V n * τ n ^ 2 * (t ^ 2 / 2))) : ℝ) : ℂ) := by
    intro n
    simp only [hB]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, sum_neg_distrib]
    congr 3
    unfold V
    rw [sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hBl : Tendsto Bb atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
    have := ((Vtau_lim.mul_const (t ^ 2 / 2)).neg.rexp)
    rw [one_mul] at this
    exact ((Complex.continuous_ofReal.tendsto _).comp this).congr fun n => (hBe n).symm
  have hAB : Tendsto (fun n => A n - Bb n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => S3 n * τ n ^ 3) atTop (𝓝 0) :=
      of_sq_le _ 100000 (good_ev.mono fun n hn => S3_tau hn)
    have h := h0.const_mul (3 * |t| ^ 3)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [good_ev] with n hn
    have hτ := tau_pos hn
    refine (prod_diff (NN n) _ _ (fun i => ?_) (fun i => ?_)).trans ?_
    · rw [norm_mul]
      have e1 : ‖Complex.exp (-(Complex.I * (od i * (pk n i * (((i:ℝ) + 1) * (τ n * t))) : ℝ)))‖ = 1 := by
        rw [← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
      rw [e1, mul_one]
      refine (ff_norm _ _ _).trans ?_
      rw [Real.exp_le_one_iff]
      have := mul_nonneg (rk_nonneg n i) (sub_nonneg.2 (Real.cos_le_one (((i:ℝ) + 1) * (τ n * t))))
      linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := mul_nonneg (rk_nonneg n i) (sq_nonneg (((i:ℝ) + 1) * (τ n * t)))
      linarith
    · have hterm : ∀ i ∈ range (NN n), ‖ff n i (τ n * t) *
          Complex.exp (-(Complex.I * (od i * (pk n i * (((i:ℝ) + 1) * (τ n * t))) : ℝ))) -
          ((Real.exp (-(rk n i * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
          3 * |t| ^ 3 * (((i:ℝ) + 1) ^ 3 * rk n i * τ n ^ 3) := by
        intro i _
        refine (ff_factor n i _ _ rfl).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
        ring
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← mul_sum, ← sum_mul]; rfl
  have hph : Tendsto (fun n => Complex.exp (Complex.I * ((mu n - n) * τ n * t : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => (mu n - n) * τ n) atTop (𝓝 0) := of_sq_le _ 200 (good_ev.mono fun n hn => mu_tau hn)
    have h := h0.mul_const t
    rw [zero_mul] at h
    have h2 := ((Complex.continuous_ofReal.tendsto _).comp h).const_mul Complex.I
    have := h2.cexp
    simpa using this
  have hmain := (hAB.add hBl).mul hph
  rw [zero_add, mul_one] at hmain
  refine hmain.congr fun n => ?_
  simp only [sub_add_cancel, hA]
  unfold Ψ Φ
  rw [prod_mul_distrib, mul_assoc, ← Complex.exp_sum, ← Complex.exp_add]
  congr 2
  rw [sum_neg_distrib, ← mul_sum, ← Complex.ofReal_sum]
  have : ∑ i ∈ range (NN n), od i * (pk n i * (((i:ℝ) + 1) * (τ n * t))) = mu n * (τ n * t) := by
    unfold mu; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [this]; push_cast; ring

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### decay -/

lemma r_ge8 (y : ℝ) (h0 : 0 ≤ y) (h8 : y ≤ 8) : 1/30000 ≤ r y := by
  have e1 := Real.exp_one_lt_d9
  have a1 : Real.exp y ≤ 3000 := by
    have : Real.exp y ≤ Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
    have h2 : Real.exp 1 ^ 8 ≤ 2.7182818286 ^ 8 := pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 8
    exact this.trans (h2.trans (by norm_num))
  have a2 : 1 ≤ Real.exp y := Real.one_le_exp h0
  set x := Real.exp y with hx
  have hr : r y = x / (1 + x) ^ 2 := by unfold r P; rw [← hx]; field_simp; ring
  rw [hr, le_div_iff₀ (by positivity)]
  nlinarith

lemma Φ_bound (n M : ℕ) (hM : M ≤ NN n) (c : ℝ) (hc : ∀ i < M, c ≤ r (ss n * (i + 1))) (θ : ℝ) :
    ‖Φ n θ‖ ≤ Real.exp (-(c * ∑ i ∈ range M, od i * (1 - Real.cos (((i:ℝ) + 1) * θ)))) := by
  unfold Φ
  rw [norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ff_norm n i θ).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [sum_neg_distrib, neg_le_neg_iff, mul_sum]
  have h0 : ∀ i : ℕ, 0 ≤ 1 - Real.cos (((i:ℝ) + 1) * θ) := fun i => sub_nonneg.2 (Real.cos_le_one _)
  calc ∑ i ∈ range M, c * (od i * (1 - Real.cos (((i:ℝ) + 1) * θ))) ≤ ∑ i ∈ range M, rk n i * (1 - Real.cos (((i:ℝ) + 1) * θ)) := by
        refine sum_le_sum fun i hi => ?_
        unfold rk
        have := mul_le_mul_of_nonneg_left (hc i (mem_range.1 hi)) (mul_nonneg (od_bd i).1 (h0 i))
        nlinarith
    _ ≤ ∑ i ∈ range (NN n), rk n i * (1 - Real.cos (((i:ℝ) + 1) * θ)) :=
        sum_le_sum_of_subset_of_nonneg (range_mono hM) fun i _ _ => mul_nonneg (rk_nonneg n i) (h0 i)
    _ = _ := rfl

/-- shifting the index -/
lemma od_shift (M : ℕ) (hM : 0 < M) (f : ℝ → ℝ) : ∑ i ∈ range (M - 1), od i * f ((i:ℝ) + 1) = ∑ k ∈ range M, (1 - eps k) / 2 * f k := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  rw [Nat.add_sub_cancel, sum_range_succ', eps_zero, sub_self, zero_div, zero_mul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [od_eq]; push_cast; ring

lemma sum_od2 (M : ℕ) : ∑ j ∈ range M, 4 * (j:ℝ) ^ 2 ≤ ∑ k ∈ range (2 * M), (1 - eps k) / 2 * (k:ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, show 2 * (M+1) = 2*M+1+1 by ring, sum_range_succ, sum_range_succ, eps_even, eps_odd]
    have h := abs_le.1 (eps_abs M).le
    push_cast
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + eps M) (by positivity : (0:ℝ) ≤ 4 * (M:ℝ) + 1)]

lemma sum_sq4 (M : ℕ) (hM : 4 ≤ M) : 1/2 * (M:ℝ) ^ 3 ≤ ∑ j ∈ range M, 4 * (j:ℝ) ^ 2 := by
  have e : ∀ M : ℕ, ∑ j ∈ range M, 4 * (j:ℝ) ^ 2 = 2/3 * (M:ℝ) * ((M:ℝ)-1) * (2*(M:ℝ)-1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [e]
  have : (4:ℝ) ≤ M := by exact_mod_cast hM
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) (by nlinarith : (0:ℝ) ≤ 2/3 * (M-1) * (2*M-1) - 1/2 * M^2)]

lemma tm_prod (R : ℕ) : ∀ z : ℂ, ∑ k ∈ range (2 ^ R), (eps k : ℂ) * z ^ k = ∏ j ∈ range R, (1 - z ^ (2 ^ j)) := by
  induction R with
  | zero => intro z; simp [eps_zero]
  | succ R ih =>
    intro z
    have hp : ∀ m : ℕ, ∑ k ∈ range (2 * m), (eps k : ℂ) * z ^ k = (1 - z) * ∑ j ∈ range m, (eps j : ℂ) * (z ^ 2) ^ j := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [show 2 * (m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, ihm, sum_range_succ, eps_even, eps_odd]
        push_cast; rw [← pow_mul]; ring
    rw [pow_succ, mul_comm (2 ^ R) 2, hp, ih, prod_range_succ']
    rw [mul_comm]
    congr 1
    · refine prod_congr rfl fun j _ => ?_
      rw [← pow_mul, pow_succ, mul_comm 2]
    · simp

lemma norm_one_sub (θ : ℝ) (m : ℕ) : ‖1 - Complex.exp (Complex.I * θ) ^ m‖ = 2 * |Real.sin (m * θ / 2)| := by
  rw [← Complex.exp_nat_mul, norm_sub_rev, show (m:ℂ) * (Complex.I * θ) = Complex.I * ((m * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]

lemma sin_pair (x : ℝ) : |Real.sin x| * |Real.sin (2 * x)| ≤ 77/100 := by
  rw [← abs_mul, ← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs, Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq x
  set c := Real.cos x ^ 2 with hc
  have hc0 : 0 ≤ c := sq_nonneg _
  have e : (Real.sin x * (2 * Real.sin x * Real.cos x)) ^ 2 = 4 * (1 - c) ^ 2 * c := by
    have : Real.sin x ^ 2 = 1 - c := by linarith
    calc (Real.sin x * (2 * Real.sin x * Real.cos x)) ^ 2 = 4 * (Real.sin x ^ 2) ^ 2 * c := by rw [hc]; ring
      _ = _ := by rw [this]
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg (Real.sin x)]
  rw [e]
  nlinarith [mul_nonneg (sq_nonneg (c - 1/3)) (by linarith : (0:ℝ) ≤ 4/3 - c)]

lemma tm_small (R : ℕ) (θ : ℝ) : ‖∑ k ∈ range (2 ^ (R+4)), (eps k : ℂ) * Complex.exp (Complex.I * θ) ^ k‖ ≤ 2 ^ (R+4) * (6/10) := by
  rw [tm_prod, norm_prod]
  simp only [norm_one_sub]
  rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_succ]
  have h1 : ∏ j ∈ range R, (2 * |Real.sin (((2 ^ j : ℕ):ℝ) * θ / 2)|) ≤ 2 ^ R := by
    rw [← card_range R, ← prod_const, card_range]
    refine prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
    have := Real.abs_sin_le_one (((2 ^ j : ℕ):ℝ) * θ / 2)
    linarith
  have h2 := sin_pair (((2 ^ R : ℕ):ℝ) * θ / 2)
  have h3 := sin_pair (((2 ^ (R+2) : ℕ):ℝ) * θ / 2)
  rw [show 2 * (((2 ^ R : ℕ):ℝ) * θ / 2) = ((2 ^ (R+1) : ℕ):ℝ) * θ / 2 by push_cast; ring] at h2
  rw [show 2 * (((2 ^ (R+2) : ℕ):ℝ) * θ / 2) = ((2 ^ (R+3) : ℕ):ℝ) * θ / 2 by push_cast; ring] at h3
  set a := |Real.sin (((2 ^ R : ℕ):ℝ) * θ / 2)|
  set b := |Real.sin (((2 ^ (R+1) : ℕ):ℝ) * θ / 2)|
  set c := |Real.sin (((2 ^ (R+2) : ℕ):ℝ) * θ / 2)|
  set d := |Real.sin (((2 ^ (R+3) : ℕ):ℝ) * θ / 2)|
  set A := ∏ j ∈ range R, (2 * |Real.sin (((2 ^ j : ℕ):ℝ) * θ / 2)|)
  have hA : 0 ≤ A := prod_nonneg fun _ _ => by positivity
  have hcd : 0 ≤ c * d := by positivity
  have hab : 0 ≤ a * b := by positivity
  have h4 : (a * b) * (c * d) ≤ 6/10 := by nlinarith
  calc A * (2 * a) * (2 * b) * (2 * c) * (2 * d) = A * (16 * ((a * b) * (c * d))) := by ring
    _ ≤ 2 ^ R * (16 * (6/10)) := mul_le_mul h1 (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

lemma dir_small (N : ℕ) (θ : ℝ) (h0 : 0 < θ) (hpi : θ ≤ π) : ‖∑ k ∈ range N, Complex.exp (Complex.I * θ) ^ k‖ ≤ π / θ := by
  have hp := Real.pi_pos
  have h := congrArg norm (geom_sum_mul (Complex.exp (Complex.I * θ)) N)
  rw [norm_mul] at h
  have e1 : ‖Complex.exp (Complex.I * θ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
    rw [norm_sub_rev]; have := norm_one_sub θ 1; simpa using this
  have e2 : ‖Complex.exp (Complex.I * θ) ^ N - 1‖ ≤ 2 := by
    rw [norm_sub_rev, norm_one_sub]; have := Real.abs_sin_le_one ((N:ℝ) * θ / 2); linarith
  have e3 : θ / π ≤ |Real.sin (θ / 2)| := by
    have := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    refine le_trans (le_of_eq ?_) (this.trans (le_abs_self _))
    field_simp
  rw [e1] at h
  rw [← h] at e2
  rw [le_div_iff₀ h0]
  have h5 := norm_nonneg (∑ k ∈ range N, Complex.exp (Complex.I * θ) ^ k)
  have h6 : ‖∑ k ∈ range N, Complex.exp (Complex.I * θ) ^ k‖ * (2 * (θ / π)) ≤ 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) h5) e2
  have h7 : ‖∑ k ∈ range N, Complex.exp (Complex.I * θ) ^ k‖ * (2 * (θ / π)) = 2 / π * (‖∑ k ∈ range N, Complex.exp (Complex.I * θ) ^ k‖ * θ) := by field_simp
  rw [h7, div_mul_eq_mul_div, div_le_iff₀ hp] at h6
  linarith

lemma far_sum (R : ℕ) (θ : ℝ) (h0 : 0 < θ) (hpi : θ ≤ π) (hθ : π / θ ≤ 3/10 * 2 ^ (R+4)) :
    1/20 * 2 ^ (R+4) ≤ ∑ k ∈ range (2 ^ (R+4)), (1 - eps k) / 2 * (1 - Real.cos (k * θ)) := by
  have hre : ∀ k : ℕ, (Complex.exp (Complex.I * θ) ^ k).re = Real.cos (k * θ) := by
    intro k
    rw [← Complex.exp_nat_mul, show (k:ℂ) * (Complex.I * θ) = ((k * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
  have hD : |∑ k ∈ range (2 ^ (R+4)), Real.cos (k * θ)| ≤ π / θ := by
    have e : ∑ k ∈ range (2 ^ (R+4)), Real.cos (k * θ) = (∑ k ∈ range (2 ^ (R+4)), Complex.exp (Complex.I * θ) ^ k).re := by
      rw [Complex.re_sum]; exact sum_congr rfl fun k _ => (hre k).symm
    rw [e]; exact (Complex.abs_re_le_norm _).trans (dir_small _ θ h0 hpi)
  have hT : |∑ k ∈ range (2 ^ (R+4)), eps k * Real.cos (k * θ)| ≤ 2 ^ (R+4) * (6/10) := by
    have e : ∑ k ∈ range (2 ^ (R+4)), eps k * Real.cos (k * θ) = (∑ k ∈ range (2 ^ (R+4)), (eps k : ℂ) * Complex.exp (Complex.I * θ) ^ k).re := by
      rw [Complex.re_sum]; exact sum_congr rfl fun k _ => by rw [Complex.re_ofReal_mul, hre]
    rw [e]; exact (Complex.abs_re_le_norm _).trans (tm_small R θ)
  have hE : ∑ k ∈ range (2 ^ (R+4)), eps k = 0 := by
    have := tm_prod (R+4) 1
    rw [prod_eq_zero (mem_range.2 (show 0 < R+4 by omega)) (by simp)] at this
    simp only [one_pow, mul_one] at this
    exact_mod_cast this
  have e : ∑ k ∈ range (2 ^ (R+4)), (1 - eps k) / 2 * (1 - Real.cos (k * θ)) =
      1/2 * (2 ^ (R+4) - ∑ k ∈ range (2 ^ (R+4)), eps k - ∑ k ∈ range (2 ^ (R+4)), Real.cos (k * θ) + ∑ k ∈ range (2 ^ (R+4)), eps k * Real.cos (k * θ)) := by
    have h1 : ∀ k ∈ range (2 ^ (R+4)), (1 - eps k) / 2 * (1 - Real.cos (k * θ)) = 1/2 * (1 - eps k - Real.cos (k * θ) + eps k * Real.cos (k * θ)) := fun k _ => by ring
    rw [sum_congr rfl h1, ← mul_sum, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    push_cast; ring
  rw [e, hE]
  have := abs_le.1 hD
  have := abs_le.1 hT
  linarith

noncomputable def Qq (n : ℕ) : ℕ := Nat.log 2 ⌊1 / ss n⌋₊

lemma one_sub_cos (x : ℝ) (hx : |x| ≤ π) : x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  have : (1:ℝ)/5 ≤ 2 / π ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  nlinarith [sq_nonneg x]

section good2
variable {n : ℕ} (hn : 100 ≤ n)
include hn

lemma Q_bd : (2:ℝ) ^ Qq n * ss n ≤ 1 ∧ 1 < 2 ^ (Qq n + 1) * ss n ∧ 3 ≤ Qq n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have h15 : 15 ≤ 1 / ss n := by rw [le_div_iff₀ hs]; linarith
  have hf : 15 ≤ ⌊1 / ss n⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h1 : 2 ^ Qq n ≤ ⌊1 / ss n⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2 : ⌊1 / ss n⌋₊ < 2 ^ (Qq n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · have : (2:ℝ) ^ Qq n ≤ 1 / ss n := le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    rwa [le_div_iff₀ hs] at this
  · have : 1 / ss n < 2 ^ (Qq n + 1) := by
      have := Nat.lt_floor_add_one (1 / ss n)
      have h3 : ((⌊1 / ss n⌋₊ + 1 : ℕ):ℝ) ≤ ((2 ^ (Qq n + 1) : ℕ):ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    rwa [div_lt_iff₀ hs] at this
  · exact Nat.le_log_of_pow_le (by norm_num) (by omega)

lemma NN_big : 8 / ss n ≤ 4 * n := by
  have hs := s_pos hn
  have h1 := s_sq_n hn
  have hk := κ_bd
  have hsl := s_le hn
  rw [div_le_iff₀ hs]
  have : 8 * ss n ≤ 4 * n * ss n * ss n := by nlinarith
  nlinarith

lemma nearB (θ : ℝ) (hθ : |θ| ≤ 3 * ss n) : ‖Φ n θ‖ ≤ Real.exp (-(1/5000 * (θ / τ n) ^ 2)) := by
  have hs := s_pos hn
  have hκ := κ_pos
  have hk := κ_bd
  obtain ⟨q1, q2, q3⟩ := Q_bd hn
  have hbig := NN_big hn
  have h2Q : (2:ℝ) ^ Qq n ≤ 1 / ss n := by rw [le_div_iff₀ hs]; exact q1
  have hMN : 2 ^ Qq n - 1 ≤ NN n := by
    have : ((2 ^ Qq n : ℕ):ℝ) ≤ ((4 * n : ℕ):ℝ) := by
      push_cast
      have : 1 / ss n ≤ 8 / ss n := div_le_div_of_nonneg_right (by norm_num) hs.le
      linarith
    have : 2 ^ Qq n ≤ 4 * n := by exact_mod_cast this
    unfold NN; omega
  have hk1 : ∀ i : ℕ, i < 2 ^ Qq n - 1 → ss n * ((i:ℝ) + 1) ≤ 1 := by
    intro i hi
    have : ((i + 1 : ℕ):ℝ) ≤ ((2 ^ Qq n : ℕ):ℝ) := by exact_mod_cast (by omega : i + 1 ≤ 2 ^ Qq n)
    push_cast at this
    nlinarith
  have h := Φ_bound n (2 ^ Qq n - 1) hMN (19/100) (fun i hi => r_ge _ (by
    have := hk1 i hi
    rw [abs_of_nonneg (by positivity)]; exact this)) θ
  refine h.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have hlow : θ ^ 2 / 5 * ∑ i ∈ range (2 ^ Qq n - 1), od i * ((i:ℝ) + 1) ^ 2 ≤ ∑ i ∈ range (2 ^ Qq n - 1), od i * (1 - Real.cos (((i:ℝ) + 1) * θ)) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hx : |((i:ℝ) + 1) * θ| ≤ π := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
      have := hk1 i (mem_range.1 hi)
      have h3 : ((i:ℝ) + 1) * |θ| ≤ ((i:ℝ) + 1) * (3 * ss n) := mul_le_mul_of_nonneg_left hθ (by positivity)
      nlinarith [Real.pi_gt_three]
    have h1 := mul_le_mul_of_nonneg_left (one_sub_cos _ hx) (od_bd i).1
    calc θ ^ 2 / 5 * (od i * ((i:ℝ) + 1) ^ 2) = od i * ((((i:ℝ) + 1) * θ) ^ 2 / 5) := by ring
      _ ≤ _ := h1
  have hS : 1/2 * ((2:ℝ) ^ (Qq n - 1)) ^ 3 ≤ ∑ i ∈ range (2 ^ Qq n - 1), od i * ((i:ℝ) + 1) ^ 2 := by
    rw [od_shift (2 ^ Qq n) (by positivity) (fun x => x ^ 2)]
    have e : 2 ^ Qq n = 2 * 2 ^ (Qq n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e]
    have h4 : 4 ≤ 2 ^ (Qq n - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := (sum_sq4 _ h4).trans (sum_od2 (2 ^ (Qq n - 1)))
    push_cast at this
    exact this
  have hM : 1 / (4 * ss n) ≤ (2:ℝ) ^ (Qq n - 1) := by
    rw [div_le_iff₀ (by positivity)]
    have e : (2:ℝ) ^ (Qq n + 1) = 4 * 2 ^ (Qq n - 1) := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [e] at q2; linarith
  have hM3 : (1 / (4 * ss n)) ^ 3 ≤ ((2:ℝ) ^ (Qq n - 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hM 3
  have e : (θ / τ n) ^ 2 = κ * θ ^ 2 / ss n ^ 3 := by rw [div_pow, tau_sq hn]; field_simp
  have hfin : 1/5000 * (κ * θ ^ 2 / ss n ^ 3) ≤ 19/100 * (θ ^ 2 / 5 * (1/2 * (1 / (4 * ss n)) ^ 3)) := by
    have e1 : 19/100 * (θ ^ 2 / 5 * (1/2 * (1 / (4 * ss n)) ^ 3)) = 19/64000 * (θ ^ 2 / ss n ^ 3) := by field_simp; ring
    have e2 : 1/5000 * (κ * θ ^ 2 / ss n ^ 3) = κ/5000 * (θ ^ 2 / ss n ^ 3) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [e]
  refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlow
  linarith

lemma farB' (θ : ℝ) (h0 : 3 * ss n ≤ θ) (hpi : θ ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (200000 * ss n))) := by
  have hs := s_pos hn
  have hθ : 0 < θ := by linarith
  obtain ⟨q1, q2, q3⟩ := Q_bd hn
  have hbig := NN_big hn
  obtain ⟨R, hR⟩ : ∃ R, Qq n + 3 = R + 4 := ⟨Qq n - 1, by omega⟩
  have e8 : (2:ℝ) ^ (R+4) = 8 * 2 ^ Qq n := by rw [← hR, pow_add]; ring
  have hup : (2:ℝ) ^ (R+4) * ss n ≤ 8 := by rw [e8]; linarith
  have hlo : 4 < (2:ℝ) ^ (R+4) * ss n := by rw [e8]; rw [pow_succ] at q2; linarith
  have hMN : 2 ^ (R+4) - 1 ≤ NN n := by
    have h1 : (2:ℝ) ^ (R+4) ≤ 8 / ss n := by rw [le_div_iff₀ hs]; exact hup
    have : ((2 ^ (R+4) : ℕ):ℝ) ≤ ((4 * n : ℕ):ℝ) := by push_cast; linarith
    have : 2 ^ (R+4) ≤ 4 * n := by exact_mod_cast this
    unfold NN; omega
  have h := Φ_bound n (2 ^ (R+4) - 1) hMN (1/30000) (fun i hi => r_ge8 _ (by positivity) (by
    have : ((i + 1 : ℕ):ℝ) ≤ ((2 ^ (R+4) : ℕ):ℝ) := by exact_mod_cast (by omega : i + 1 ≤ 2 ^ (R+4))
    push_cast at this
    nlinarith)) θ
  refine h.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [od_shift (2 ^ (R+4)) (by positivity) (fun x => 1 - Real.cos (x * θ))]
  have hfar := far_sum R θ hθ hpi (by
    rw [div_le_iff₀ hθ]
    have := Real.pi_lt_d2
    have hp : (0:ℝ) < 2 ^ (R+4) := by positivity
    have : 3/10 * (2:ℝ) ^ (R+4) * (3 * ss n) ≤ 3/10 * 2 ^ (R+4) * θ := mul_le_mul_of_nonneg_left h0 (by positivity)
    nlinarith)
  have h4 : 4 / ss n ≤ (2:ℝ) ^ (R+4) := by rw [div_le_iff₀ hs]; exact hlo.le
  have e : 1 / (200000 * ss n) ≤ 1/30000 * (1/20 * (4 / ss n)) := by
    have : 1/30000 * (1/20 * (4 / ss n)) = 4/600000 * (1 / ss n) := by ring
    have e2 : 1 / (200000 * ss n) = 1/200000 * (1 / ss n) := by field_simp
    rw [this, e2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  linarith

omit hn in
lemma Φ_neg (n : ℕ) (θ : ℝ) : ‖Φ n (-θ)‖ = ‖Φ n θ‖ := by
  have : Φ n (-θ) = (starRingEnd ℂ) (Φ n θ) := by
    unfold Φ
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    unfold ff
    split_ifs
    · rw [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 4; push_cast; ring
    · rw [map_one]
  rw [this, Complex.norm_conj]

lemma farB (θ : ℝ) (h0 : 3 * ss n ≤ |θ|) (hpi : |θ| ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (200000 * ss n))) := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at h0 hpi; exact farB' hn θ h0 hpi
  · rw [abs_of_nonpos h] at h0 hpi
    rw [← Φ_neg]; exact farB' hn (-θ) h0 hpi

omit hn in
lemma Ψ_norm (n : ℕ) (t : ℝ) : ‖Ψ n t‖ = ‖Φ n (τ n * t)‖ := by
  unfold Ψ
  rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]

end good2

lemma inv_s_top : Tendsto (fun n => 1 / ss n) atTop atTop := by
  have h2 : Tendsto ss atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨s_tendsto, good_ev.mono fun n hn => s_pos hn⟩
  have := tendsto_inv_nhdsGT_zero.comp h2
  exact this.congr fun n => by simp [one_div]

lemma far_small : ∀ᶠ n : ℕ in atTop, (1 + (π / τ n) ^ 2) * Real.exp (-(1 / (200000 * ss n))) ≤ 1 := by
  have hx : Tendsto (fun n : ℕ => 1 / ss n / 200000) atTop atTop := inv_s_top.atTop_div_const (by norm_num)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hx).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (20 * 200000 ^ 3) by positivity))
  filter_upwards [good_ev, h2] with n hn a2
  have hs := s_pos hn
  have hsl := s_le hn
  have hκ := κ_bd
  have hκ0 := κ_pos
  simp only [Function.comp] at a2
  have e0 : 1 / ss n / 200000 = 1 / (200000 * ss n) := by field_simp
  rw [e0] at a2
  set E := Real.exp (-(1 / (200000 * ss n))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : (1 / (200000 * ss n)) ^ 3 * E = E / ss n ^ 3 / 200000 ^ 3 := by field_simp
  rw [e1, div_lt_div_iff₀ (by positivity) (by positivity)] at a2
  have c5 : 1 + (π / τ n) ^ 2 ≤ 20 / ss n ^ 3 := by
    rw [div_pow, tau_sq hn, div_div_eq_mul_div, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    have hp : π ^ 2 ≤ 10 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have : ss n ^ 3 ≤ 1 := pow_le_one₀ hs.le (by linarith)
    nlinarith
  calc (1 + (π / τ n) ^ 2) * E ≤ 20 / ss n ^ 3 * E := mul_le_mul_of_nonneg_right c5 hE0.le
    _ = 20 * (E / ss n ^ 3) := by ring
    _ ≤ 1 := by
        have : E / ss n ^ 3 * (20 * 200000 ^ 3) < 1 * 200000 ^ 3 := by linarith
        linarith

/-! ### dominated convergence -/

noncomputable def Kk (n : ℕ) (t : ℝ) : ℂ := Set.indicator (Set.Ioc (-(π / τ n)) (π / τ n)) (Ψ n) t

lemma tau_tendsto : Tendsto (fun n => π / τ n) atTop atTop := by
  have hp := Real.pi_pos
  have h1 : Tendsto τ atTop (𝓝 0) := by
    refine of_sq_le _ 2 ?_
    filter_upwards [good_ev] with n hn
    have hs := s_pos hn
    have h6 := s_le hn
    have hk := κ_bd
    rw [tau_sq hn, div_le_iff₀ κ_pos]
    have : ss n ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have h2 : Tendsto τ atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨h1, good_ev.mono fun n hn => tau_pos hn⟩
  exact (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop hp

lemma Kk_lim (t : ℝ) : Tendsto (fun n => Kk n t) atTop (𝓝 ((Real.exp (-(1/2) * t ^ 2) : ℝ) : ℂ)) := by
  have h := clt t
  rw [show -(t ^ 2 / 2) = -(1/2) * t ^ 2 by ring] at h
  refine h.congr' ?_
  filter_upwards [tau_tendsto.eventually_gt_atTop |t|] with n hn
  unfold Kk
  have a1 := abs_lt.1 hn
  rw [Set.indicator_of_mem]
  exact ⟨a1.1, a1.2.le⟩

lemma Kk_bound : ∀ᶠ n : ℕ in atTop, ∀ t, ‖Kk n t‖ ≤ Real.exp (-(1/5000) * t ^ 2) + (1 + t ^ 2)⁻¹ := by
  filter_upwards [good_ev, far_small] with n hn hf t
  have hτ := tau_pos hn
  have hs := s_pos hn
  unfold Kk
  by_cases ht : t ∈ Set.Ioc (-(π / τ n)) (π / τ n)
  · rw [Set.indicator_of_mem ht, Ψ_norm]
    have ht' : |t| ≤ π / τ n := abs_le.2 ⟨ht.1.le, ht.2⟩
    by_cases hc : |τ n * t| ≤ 3 * ss n
    · have h := nearB hn _ hc
      rw [mul_div_cancel_left₀ _ hτ.ne'] at h
      rw [neg_mul]
      have : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      linarith
    · have hpi : |τ n * t| ≤ π := by
        rw [abs_mul, abs_of_pos hτ]
        rwa [le_div_iff₀ hτ, mul_comm] at ht'
      have h := farB hn _ (not_le.1 hc).le hpi
      have h2 : Real.exp (-(1 / (200000 * ss n))) ≤ (1 + t ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        have : t ^ 2 ≤ (π / τ n) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
        have := Real.exp_pos (-(1 / (200000 * ss n)))
        nlinarith
      have := Real.exp_pos (-(1/5000) * t ^ 2)
      linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

lemma Kk_int : Tendsto (fun n => ∫ t, Kk n t) atTop (𝓝 ((Real.sqrt (2 * π) : ℝ) : ℂ)) := by
  have hlim : ∫ t : ℝ, Real.exp (-(1/2) * t ^ 2) = Real.sqrt (2 * π) := by
    rw [integral_gaussian]; congr 1; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(1/5000) * t ^ 2) + (1 + t ^ 2)⁻¹) ?_ ?_ ?_
    (Eventually.of_forall Kk_lim)
  · refine Eventually.of_forall fun n => ?_
    unfold Kk
    exact (Ψ_cont n).aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Kk_bound.mono fun n h => Eventually.of_forall h
  · exact (integrable_exp_neg_mul_sq (by norm_num)).add integrable_inv_one_add_sq

/-! ### coefficients -/

noncomputable def ev (p : Polynomial ℕ) (x : ℂ) : ℂ := p.eval₂ (Nat.castRingHom ℂ) x

lemma coeff_int (p : Polynomial ℕ) (s : ℝ) (m : ℕ) :
    ∫ θ in (-π)..π, ev p (Complex.exp (-s + Complex.I * θ)) * Complex.exp (-(Complex.I * (m * θ : ℝ))) =
      2 * π * ((p.coeff m : ℂ) * (Real.exp (-(s * m)) : ℝ)) := by
  have e : ∀ θ : ℝ, ev p (Complex.exp (-s + Complex.I * θ)) * Complex.exp (-(Complex.I * (m * θ : ℝ))) =
      ∑ j ∈ range (p.natDegree + 1), ((p.coeff j : ℂ) * (Real.exp (-(s * j)) : ℝ)) * Complex.exp (Complex.I * (((j:ℤ) - (m:ℤ) : ℤ) : ℂ) * θ) := by
    intro θ
    unfold ev
    rw [Polynomial.eval₂_eq_sum_range, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    simp only [eq_natCast]
    rw [← Complex.exp_nat_mul, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; push_cast; ring
  simp only [e]
  rw [intervalIntegral.integral_finsetSum (fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
  have : ∀ j ∈ range (p.natDegree + 1), ∫ θ in (-π)..π, ((p.coeff j : ℂ) * (Real.exp (-(s * j)) : ℝ)) *
      Complex.exp (Complex.I * (((j:ℤ) - (m:ℤ) : ℤ) : ℂ) * θ) =
      if j = m then 2 * (π:ℂ) * ((p.coeff m : ℂ) * (Real.exp (-(s * m)) : ℝ)) else 0 := by
    intro j _
    rw [intervalIntegral.integral_const_mul, int_exp]
    by_cases h : j = m
    · subst h; simp; ring
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [sum_congr rfl this, sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h)]; simp



open OMA.S_oeis_a116492

open scoped Classical in
noncomputable def pol (n : ℕ) : Polynomial ℕ := ∏ i ∈ range (NN n), if Odd ((Nat.digits 2 (i+1)).sum) then 1 + Polynomial.X ^ (i+1) else 1

open scoped Classical in
lemma count_eq (n : ℕ) : (pol n).coeff n = count n := by
  set O : Finset ℕ := (Finset.Icc 1 (NN n)).filter (fun k => Odd ((Nat.digits 2 k).sum)) with hO
  have h1 : pol n = ∏ k ∈ O, (1 + Polynomial.X ^ k) := by
    unfold pol
    rw [hO, prod_filter]
    have hI : Finset.Icc 1 (NN n) = Finset.Ico 1 (NN n + 1) := by ext x; simp
    rw [hI, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    exact prod_congr rfl fun i _ => by rw [add_comm 1 i]
  rw [h1, prod_one_add]
  have hps : ∀ S : Finset ℕ, ∏ k ∈ S, (Polynomial.X : Polynomial ℕ) ^ k = Polynomial.X ^ (∑ k ∈ S, k) := fun S =>
    prod_pow_eq_pow_sum S (fun k => k) Polynomial.X
  simp only [hps]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [sum_boole]
  unfold count
  symm
  simp only [Nat.cast_id]
  refine card_bij (fun p _ => p.parts.toFinset) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hnd, hodd⟩ := (mem_filter.1 hp).2
    refine mem_filter.2 ⟨mem_powerset.2 fun k hk => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hk
      have hle : k ≤ n := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hk
      refine mem_filter.2 ⟨mem_Icc.2 ⟨p.parts_pos hk, ?_⟩, hodd k hk⟩
      unfold NN; omega
    · have : ∑ i ∈ p.parts.toFinset, i = p.parts.sum := by
        rw [sum_eq_multiset_sum, Multiset.toFinset_val, hnd.dedup, Multiset.map_id']
      rw [this, p.parts_sum]
  · intro p hp q hq h
    obtain ⟨hp1, _⟩ := (mem_filter.1 hp).2
    obtain ⟨hq1, _⟩ := (mem_filter.1 hq).2
    have := congrArg Finset.val h
    rw [Multiset.toFinset_val, Multiset.toFinset_val, hp1.dedup, hq1.dedup] at this
    exact Nat.Partition.ext this
  · intro S hS
    obtain ⟨h2, h3⟩ := mem_filter.1 hS
    have hsub := mem_powerset.1 h2
    refine ⟨⟨S.val, fun {i} hi => ?_, ?_⟩, ?_, ?_⟩
    · exact (mem_Icc.1 (mem_filter.1 (hsub hi)).1).1
    · rw [h3, sum_eq_multiset_sum, Multiset.map_id']
    · refine mem_filter.2 ⟨mem_univ _, S.nodup, fun k hk => (mem_filter.1 (hsub hk)).2⟩
    · simp

lemma ev_pol (n : ℕ) (θ : ℝ) : ev (pol n) (Complex.exp (-(ss n) + Complex.I * θ)) = (Real.exp (lZ n) : ℝ) * Φ n θ := by
  unfold ev pol lZ Φ
  rw [Polynomial.eval₂_finset_prod, Real.exp_sum, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold od ff
  by_cases ho : Odd ((Nat.digits 2 (i+1)).sum)
  · simp only [ho, if_true, one_mul]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have hw : Real.exp (g (ss n * (i + 1))) = 1 + Real.exp (-(ss n * (i + 1))) := by
      unfold g; rw [Real.exp_log (by positivity)]
    set w := Real.exp (-(ss n * (i + 1))) with hwd
    have hw0 : 0 < w := Real.exp_pos _
    have hp : pk n i = w / (1 + w) := by
      unfold pk P
      have : Real.exp (ss n * (i + 1)) = w⁻¹ := by rw [hwd, ← Real.exp_neg, neg_neg]
      rw [this]; field_simp; ring
    have hpc : ((1 + w : ℝ) : ℂ) * (pk n i : ℂ) = (w : ℂ) := by
      rw [← Complex.ofReal_mul, hp]; congr 1; field_simp
    have hnw : Complex.exp (-(ss n) + Complex.I * θ) ^ (i + 1) = (w:ℂ) * Complex.exp (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) := by
      rw [hwd, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hnw, hw, mul_add, mul_one, ← mul_assoc, hpc]
    push_cast; ring
  · simp only [ho, if_false, zero_mul, Real.exp_zero]
    simp

lemma main_id {n : ℕ} (hn : 100 ≤ n) : 2 * π * ((count n : ℂ) * (Real.exp (-(ss n * n)) : ℝ)) =
    ((Real.exp (lZ n) * τ n : ℝ) : ℂ) * ∫ t, Kk n t := by
  have hτ := tau_pos hn
  have hp := Real.pi_pos
  have h := coeff_int (pol n) (ss n) n
  rw [count_eq] at h
  rw [← h]
  simp only [ev_pol, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have hK : ∫ t, Kk n t = ((τ n)⁻¹ : ℝ) * ∫ θ in (-π)..π, Φ n θ * Complex.exp (-(Complex.I * (n * θ : ℝ))) := by
    have hab : -(π / τ n) ≤ π / τ n := by
      have : 0 < π / τ n := by positivity
      linarith
    unfold Kk
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab]
    have := intervalIntegral.integral_comp_mul_left (a := -(π / τ n)) (b := π / τ n)
      (fun θ => Φ n θ * Complex.exp (-(Complex.I * (n * θ : ℝ)))) hτ.ne'
    rw [mul_neg, mul_div_cancel₀ _ hτ.ne', Complex.real_smul] at this
    exact this
  rw [hK]
  have : (τ n : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  push_cast
  field_simp

lemma main_re {n : ℕ} (hn : 100 ≤ n) : 2 * π * ((count n : ℝ) * Real.exp (-(ss n * n))) =
    Real.exp (lZ n) * τ n * (∫ t, Kk n t).re := by
  have h := congrArg Complex.re (main_id hn)
  rw [Complex.re_ofReal_mul] at h
  rw [← h]
  have : (2 * (π:ℂ) * ((count n : ℂ) * (Real.exp (-(ss n * n)) : ℝ))) = ((2 * π * ((count n : ℝ) * Real.exp (-(ss n * n))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

lemma const_val {n : ℕ} (hn : 100 ≤ n) : Real.exp (Real.log 2 / 4) * (τ n * (n:ℝ) ^ ((3:ℝ)/4)) * (Real.sqrt (2 * π) / (2 * π)) =
    1 / (2 * (12:ℝ) ^ ((1:ℝ)/4)) := by
  have h0 : (0:ℝ) < n := by have := n_pos hn; linarith
  have hp := Real.pi_pos
  have hτ := tau_pos hn
  have hs := s_pos hn
  have hκ := κ_pos
  have e1 : Real.exp (Real.log 2 / 4) ^ 4 = 2 := by
    rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ) * (Real.log 2 / 4) = Real.log 2 by push_cast; ring, Real.exp_log (by norm_num)]
  have e2 : ((n:ℝ) ^ ((3:ℝ)/4)) ^ 4 = (n:ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have e3 : ((12:ℝ) ^ ((1:ℝ)/4)) ^ 4 = 12 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have e4 : τ n ^ 4 = κ / (8 * (n:ℝ) ^ 3) := by
    have : τ n ^ 4 = (ss n ^ 2) ^ 3 / κ ^ 2 := by
      rw [show τ n ^ 4 = (τ n ^ 2) ^ 2 by ring, tau_sq hn]; field_simp
    rw [this, s_sq hn]; field_simp; norm_num
  have e5 : Real.sqrt (2 * π) ^ 4 = 4 * π ^ 2 := by
    rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]; ring
  have p1 : 0 < (n:ℝ) ^ ((3:ℝ)/4) := Real.rpow_pos_of_pos h0 _
  have p2 : 0 < (12:ℝ) ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos (by norm_num) _
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (4:ℕ) ≠ 0)).1 ?_
  rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow, e1, e2, e3, e4, e5]
  unfold κ
  field_simp
  norm_num

end QDist

open QDist Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a116492.main := by
  have hp := Real.pi_pos
  have hE : Tendsto (fun n : ℕ => lZ n - (κ / (2 * ss n) + Real.log 2 / 4)) atTop (𝓝 0) := by
    have h := s_tendsto.const_mul 30
    rw [mul_zero] at h
    exact squeeze_zero_norm' (good_ev.mono fun n hn => lZ_bd hn) h
  have hI : Tendsto (fun n => (∫ t, Kk n t).re) atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    have := (Complex.continuous_re.tendsto _).comp Kk_int
    rwa [Complex.ofReal_re] at this
  have hs0 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
  have h := (hE.rexp).mul ((hI.div_const (Real.sqrt (2 * Real.pi))).mul_const (1 / (2 * (12:ℝ) ^ ((1:ℝ)/4))))
  rw [Real.exp_zero, one_mul, div_self hs0, one_mul] at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have h0 : (0:ℝ) < n := by have := n_pos hn; linarith
  have hs := s_pos hn
  have hm := main_re hn
  have hc := const_val hn
  have e1 : κ / (2 * ss n) = ss n * n := by
    rw [div_eq_iff (by positivity)]; have := s_sq_n hn; nlinarith
  have e2 : Real.pi * Real.sqrt ((n:ℝ) / 6) = 2 * (ss n * n) := by
    have hsq : (Real.pi * Real.sqrt ((n:ℝ) / 6)) ^ 2 = (2 * (ss n * n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, s_sq hn]; unfold κ; field_simp; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  set II := (∫ t, Kk n t).re with hII
  have ha : (OMA.S_oeis_a116492.count n : ℝ) = Real.exp (lZ n) * τ n * II * Real.exp (ss n * n) / (2 * Real.pi) := by
    rw [eq_div_iff (by positivity), ← hm, Real.exp_neg]
    have := Real.exp_pos (ss n * n)
    field_simp
  show _ = (OMA.S_oeis_a116492.count n : ℝ) * (n:ℝ) ^ ((3:ℝ)/4) / Real.exp (Real.pi * Real.sqrt ((n : ℝ)/6))
  rw [ha, e2, ← hc, e1]
  have hexp : Real.exp (lZ n) * Real.exp (ss n * n) = Real.exp (lZ n - (ss n * n + Real.log 2 / 4)) * Real.exp (Real.log 2 / 4) * Real.exp (2 * (ss n * n)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hl : Real.exp (lZ n) * τ n * II * Real.exp (ss n * n) / (2 * Real.pi) * (n:ℝ) ^ ((3:ℝ)/4) / Real.exp (2 * (ss n * n)) =
      (Real.exp (lZ n) * Real.exp (ss n * n)) / Real.exp (2 * (ss n * n)) * (τ n * II * (n:ℝ) ^ ((3:ℝ)/4) / (2 * Real.pi)) := by ring
  rw [hl, hexp, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  field_simp
