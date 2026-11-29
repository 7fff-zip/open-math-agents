import OMAStatements.S_oeis_a325434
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

/-! ### Bose functions -/

/-- `u/(e^u-1)`, value `1` at `0` -/
noncomputable def h1 (u : ℝ) : ℝ := (dslope Real.exp 0 u)⁻¹

lemma ds_pos (u : ℝ) : 0 < dslope Real.exp 0 u := by
  by_cases h : u = 0
  · subst h; simp
  · rw [dslope_of_ne _ h, slope_def_field, Real.exp_zero, sub_zero]
    rcases lt_or_gt_of_ne h with h | h
    · exact div_pos_of_neg_of_neg (by have : Real.exp u < Real.exp 0 := Real.exp_lt_exp.2 h; rw [Real.exp_zero] at this; linarith) h
    · exact div_pos (by have := Real.one_lt_exp_iff.2 h; linarith) h

lemma h1_eq (u : ℝ) (h : u ≠ 0) : h1 u = u / (Real.exp u - 1) := by
  unfold h1; rw [dslope_of_ne _ h, slope_def_field, Real.exp_zero, sub_zero, inv_div]
lemma h1_zero : h1 0 = 1 := by unfold h1; simp
lemma h1_pos (u : ℝ) : 0 < h1 u := inv_pos.2 (ds_pos u)
lemma h1_cont : Continuous h1 := by
  unfold h1
  have : Continuous (dslope Real.exp 0) := by
    rw [← continuousOn_univ]
    exact (continuousOn_dslope (by simp)).2 ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp.differentiableAt⟩
  exact this.inv₀ fun u => (ds_pos u).ne'

noncomputable def bm (u : ℝ) : ℝ := 1 / (Real.exp u - 1)
noncomputable def br (u : ℝ) : ℝ := bm u * (1 + bm u)
noncomputable def h2 (u : ℝ) : ℝ := h1 u ^ 2 * Real.exp u

lemma em_pos (u : ℝ) (h : 0 < u) : 0 < Real.exp u - 1 := by have := Real.one_lt_exp_iff.2 h; linarith
lemma bm_pos (u : ℝ) (h : 0 < u) : 0 < bm u := one_div_pos.2 (em_pos u h)
lemma br_pos (u : ℝ) (h : 0 < u) : 0 < br u := by have := bm_pos u h; unfold br; positivity
lemma h1_bm (u : ℝ) (h : 0 < u) : h1 u = u * bm u := by rw [h1_eq u h.ne']; unfold bm; ring
lemma h2_br (u : ℝ) (h : 0 < u) : h2 u = u ^ 2 * br u := by
  have := (em_pos u h).ne'
  unfold h2 br; rw [h1_bm u h]; unfold bm; field_simp; ring
lemma h2_cont : Continuous h2 := by unfold h2; have := h1_cont; fun_prop
lemma h2_pos (u : ℝ) : 0 < h2 u := by have := h1_pos u; unfold h2; positivity

lemma bm_deriv (u : ℝ) (h : 0 < u) : HasDerivAt bm (-br u) u := by
  have h0 := (em_pos u h).ne'
  have hd := ((Real.hasDerivAt_exp u).sub_const 1).inv h0
  refine (show HasDerivAt bm _ u from hd.congr_of_eventuallyEq (Eventually.of_forall fun z => by unfold bm; rw [one_div]; rfl)).congr_deriv ?_
  unfold br bm; field_simp; ring

lemma h1_deriv (u : ℝ) (h : 0 < u) : HasDerivAt h1 (bm u - u * br u) u := by
  have hd := (hasDerivAt_id u).mul (bm_deriv u h)
  have : h1 =ᶠ[𝓝 u] fun u => u * bm u := by
    filter_upwards [lt_mem_nhds h] with v hv using h1_bm v hv
  refine (HasDerivAt.congr_of_eventuallyEq (f := fun u => u * bm u) ?_ this)
  refine hd.congr_deriv ?_
  simp; ring

lemma h1_dneg (u : ℝ) (h : 0 < u) : bm u - u * br u ≤ 0 := by
  have h0 := em_pos u h
  have e : bm u - u * br u = (Real.exp u - 1 - u * Real.exp u) / (Real.exp u - 1) ^ 2 := by
    unfold br bm; field_simp; ring
  rw [e]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have := Real.add_one_le_exp (-u)
  have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos u]

lemma h1_anti : AntitoneOn h1 (Set.Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h1_cont.continuousOn ?_ ?_
  · intro u hu; rw [interior_Ici] at hu; exact (h1_deriv u hu).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Ici] at hu; rw [(h1_deriv u hu).deriv]; exact h1_dneg u hu

lemma h2_anti : AntitoneOn h2 (Set.Ici 0) := by
  have hd : ∀ u, 0 < u → HasDerivAt h2 (2 * h1 u * (bm u - u * br u) * Real.exp u + h1 u ^ 2 * Real.exp u) u := by
    intro u hu
    refine (((h1_deriv u hu).pow 2).mul (Real.hasDerivAt_exp u)).congr_deriv ?_
    simp only [Pi.pow_apply]
    push_cast; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h2_cont.continuousOn ?_ ?_
  · intro u hu; rw [interior_Ici] at hu; exact (hd u hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu' : 0 < u := hu
    rw [(hd u hu).deriv]
    have h0 := em_pos u hu'
    have e : 2 * h1 u * (bm u - u * br u) * Real.exp u + h1 u ^ 2 * Real.exp u =
        h1 u * Real.exp u * ((2 * (Real.exp u - 1) - u * Real.exp u - u) / (Real.exp u - 1) ^ 2) := by
      rw [h1_bm u hu']; unfold br bm; field_simp; ring
    rw [e]
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h1_pos u).le (Real.exp_pos u).le) (div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _))
    -- 2(e^u - 1) ≤ u(e^u + 1)
    have key : ∀ v, 0 ≤ v → 0 ≤ v * Real.exp v + v - 2 * Real.exp v + 2 := by
      intro v hv
      have hm : MonotoneOn (fun v => v * Real.exp v + v - 2 * Real.exp v + 2) (Set.Ici 0) := by
        have hdv : ∀ v : ℝ, HasDerivAt (fun v => v * Real.exp v + v - 2 * Real.exp v + 2) (v * Real.exp v - Real.exp v + 1) v := by
          intro v
          refine (((((hasDerivAt_id v).mul (Real.hasDerivAt_exp v)).add (hasDerivAt_id v)).sub ((Real.hasDerivAt_exp v).const_mul 2)).add_const 2).congr_deriv ?_
          simp; ring
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun v _ => (hdv v).continuousAt.continuousWithinAt) (fun v _ => (hdv v).differentiableAt.differentiableWithinAt) ?_
        intro v _
        rw [(hdv v).deriv]
        have := Real.add_one_le_exp (-v)
        have h3 : Real.exp (-v) * Real.exp v = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos v]
      have := hm (Set.self_mem_Ici) (show v ∈ Set.Ici 0 from hv) hv
      simpa using this
    have := key u hu'.le
    linarith

lemma h1_le (u : ℝ) (h : 0 ≤ u) : h1 u ≤ 1 := by rw [← h1_zero]; exact h1_anti Set.self_mem_Ici h h
lemma h2_le (u : ℝ) (h : 0 ≤ u) : h2 u ≤ 1 := by
  have : h2 0 = 1 := by unfold h2; rw [h1_zero]; simp
  rw [← this]; exact h2_anti Set.self_mem_Ici h h

/-- decay for `u ≥ 1` -/
lemma h1_decay (u : ℝ) (h : 1 ≤ u) : h1 u ≤ 2 * (u * Real.exp (-u)) := by
  rw [h1_eq u (by linarith), div_le_iff₀ (em_pos u (by linarith))]
  have h2 : 2 ≤ Real.exp u := by have := Real.add_one_le_exp u; linarith
  have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-u)
  have : u * Real.exp (-u) * Real.exp u = u := by rw [mul_assoc, h3, mul_one]
  nlinarith

/-! ### integrals of Bose functions -/

lemma h1_rel (u : ℝ) (h : 0 ≤ u) : h1 u = u * P u + h1 (2 * u) := by
  rcases h.eq_or_lt with h | h
  · subst h; simp [h1_zero]
  · rw [h1_bm u h, h1_bm (2*u) (by linarith)]
    have h0 := (em_pos u h).ne'
    have h3 := (em_pos (2*u) (by linarith)).ne'
    have e : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
    unfold bm P
    rw [e] at h3 ⊢
    have hp : 1 + Real.exp u ≠ 0 := by positivity
    have hf : Real.exp u * Real.exp u - 1 = (Real.exp u - 1) * (1 + Real.exp u) := by ring
    rw [hf]
    field_simp
    ring

noncomputable def Ih (U : ℝ) : ℝ := ∫ u in (0:ℝ)..U, h1 u

lemma Ih_eq (U : ℝ) (hU : 0 ≤ U) : Ih U = 2 * (Dd 0 U - U * g U) + ∫ u in U..(2*U), h1 u := by
  have hi : ∀ a b, IntervalIntegrable h1 volume a b := fun a b => h1_cont.intervalIntegrable a b
  have e1 : Ih U = (∫ u in (0:ℝ)..U, u * P u) + ∫ u in (0:ℝ)..U, h1 (2 * u) := by
    unfold Ih
    have c1 : Continuous fun u => u * P u := by have := P_cont; fun_prop
    have c2 : Continuous fun u => h1 (2 * u) := h1_cont.comp (by fun_prop)
    rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hU] at hu
    exact h1_rel u hu.1
  have e2 : ∫ u in (0:ℝ)..U, h1 (2 * u) = 1/2 * ∫ u in (0:ℝ)..(2*U), h1 u := by
    have := intervalIntegral.integral_comp_mul_left (a := 0) (b := U) h1 (two_ne_zero)
    rw [this]; simp
  have e3 := int_uP 0 U
  simp only [sub_zero] at e3
  have e4 : (∫ u in (0:ℝ)..(2*U), h1 u) = Ih U + ∫ u in U..(2*U), h1 u :=
    (intervalIntegral.integral_add_adjacent_intervals (hi 0 U) (hi U (2*U))).symm
  rw [e2, e4, e3] at e1
  linarith

lemma Ih2 (U : ℝ) (hU : 0 ≤ U) : ∫ u in (0:ℝ)..U, h2 u = 2 * Ih U - U * h1 U := by
  have hd : ∀ u ∈ Set.Ioo 0 U, HasDerivAt (fun u => 2 * Ih u - u * h1 u) (h2 u) u := by
    intro u hu
    have h : 0 < u := hu.1
    have hI : HasDerivAt Ih (h1 u) u :=
      intervalIntegral.integral_hasDerivAt_right (h1_cont.intervalIntegrable _ _) (h1_cont.stronglyMeasurableAtFilter _ _) h1_cont.continuousAt
    refine ((hI.const_mul 2).sub ((hasDerivAt_id u).mul (h1_deriv u h))).congr_deriv ?_
    rw [h2_br u h, h1_bm u h]; simp; ring
  have hcI : Continuous Ih := by
    unfold Ih
    exact intervalIntegral.continuous_primitive (fun a b => h1_cont.intervalIntegrable a b) 0
  have hc : ContinuousOn (fun u => 2 * Ih u - u * h1 u) (Set.Icc 0 U) := by
    have := h1_cont
    exact Continuous.continuousOn (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hU hc hd (h2_cont.intervalIntegrable _ _)]
  simp [Ih]

/-! ### one geometric factor -/

/-- normalized characteristic function -/
noncomputable def Ge (m x : ℝ) : ℂ := (1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1))⁻¹

lemma De_ge (m x : ℝ) (hm : 0 ≤ m) : 1 ≤ ‖1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ := by
  have h := Complex.abs_re_le_norm (1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1))
  have e : (1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)).re = 1 + m * (1 - Real.cos x) := by
    rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]; ring
  rw [e] at h
  have := mul_nonneg hm (sub_nonneg.2 (Real.cos_le_one x))
  exact (by linarith : (1:ℝ) ≤ 1 + m * (1 - Real.cos x)).trans ((le_abs_self _).trans h)

lemma Ge_le (m x : ℝ) (hm : 0 ≤ m) : ‖Ge m x‖ ≤ 1 := by
  unfold Ge; rw [norm_inv]; exact inv_le_one_of_one_le₀ (De_ge m x hm)

lemma De_sq (m x : ℝ) : ‖1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ^ 2 = 1 + 2 * (m * (1 + m)) * (1 - Real.cos x) := by
  have e : 1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1) = ((1 - m * (Real.cos x - 1) : ℝ) : ℂ) + ((-(m * Real.sin x) : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  rw [e, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination m ^ 2 * Real.sin_sq_add_cos_sq x

/-- decay of one factor when the variance `m(1+m)` is in `[v, 1]` -/
lemma Ge_decay (m x v : ℝ) (hm : 0 ≤ m) (hv : v ≤ m * (1 + m)) (h1 : m * (1 + m) ≤ 1) :
    ‖Ge m x‖ ≤ Real.exp (-(v / 5 * (1 - Real.cos x))) := by
  set t := 1 - Real.cos x with ht
  have t0 : 0 ≤ t := sub_nonneg.2 (Real.cos_le_one x)
  have t2 : t ≤ 2 := by have := Real.neg_one_le_cos x; linarith
  set r := m * (1 + m) with hr
  have r0 : 0 ≤ r := by positivity
  have hsq := De_sq m x
  rw [← ht, ← hr] at hsq
  set D := ‖1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ with hD
  have hD1 : 1 ≤ D := De_ge m x hm
  -- exp(2 r t/5) ≤ 1 + 2 r t = D^2
  have hy : 2 * r * t ≤ 4 := by nlinarith
  have hy0 : 0 ≤ 2 * r * t := by positivity
  have hexp : Real.exp (2 * (r * t / 5)) ≤ 1 + 2 * r * t := by
    have hl : 2 * (r * t / 5) ≤ Real.log (1 + 2 * r * t) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * r * t by linarith)
      refine le_trans ?_ this
      rw [le_sub_iff_add_le, inv_eq_one_div, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      nlinarith
    calc Real.exp (2 * (r * t / 5)) ≤ Real.exp (Real.log (1 + 2 * r * t)) := Real.exp_le_exp.2 hl
      _ = _ := Real.exp_log (by linarith)
  have hE : Real.exp (r * t / 5) ≤ D := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hsq, ← Real.exp_nat_mul]; push_cast; linarith
  unfold Ge
  rw [norm_inv, ← hD, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.2 ?_) hE)
  have := mul_le_mul_of_nonneg_right hv t0
  linarith

lemma taylor2 (z : ℝ) (hz : |z| ≤ 1) : ‖Complex.exp (Complex.I * z) - (1 + Complex.I * z + (Complex.I * z) ^ 2 / 2)‖ ≤ |z| ^ 3 := by
  have hn : ‖Complex.I * (z:ℂ)‖ = |z| := by rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have := Complex.exp_bound (x := Complex.I * z) (by rw [hn]; exact hz) (n := 3) (by norm_num)
  rw [hn] at this
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  have h3 : 0 ≤ |z| ^ 3 := by positivity
  refine this.trans ?_
  nlinarith

lemma Ge_factor (m : ℝ) (hm : 0 ≤ m) (x : ℝ) :
    ‖Ge m x * Complex.exp (-(Complex.I * (m * x : ℝ))) - ((Real.exp (-(m * (1 + m) * x ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 40 * (m * (1 + m) ^ 2 * |x| ^ 3) := by
  set y := m * (1 + m) * x ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  set D := 1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1) with hD
  have hD1 : 1 ≤ ‖D‖ := De_ge m x hm
  have hD0 : D ≠ 0 := fun h => by rw [h, norm_zero] at hD1; linarith
  set e := Complex.exp (-(Complex.I * (m * x : ℝ))) with he
  have he' : e = Complex.exp (Complex.I * ((-(m * x) : ℝ) : ℂ)) := by rw [he]; congr 1; push_cast; ring
  set w := (1 + m) * |x| with hw
  have hx0 := abs_nonneg x
  have hmx : m * |x| ≤ w := by rw [hw]; nlinarith
  have hxw : |x| ≤ w := by rw [hw]; nlinarith
  set B := m * (1 + m) ^ 2 * |x| ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have hGe : Ge m x = D⁻¹ := rfl
  rw [hGe]
  by_cases hs : w ≤ 1/4
  · have hx1 : |x| ≤ 1 := by linarith
    have ht1 := taylor2 x hx1
    have ht2 := taylor2 (-(m * x)) (by rw [abs_neg, abs_mul, abs_of_nonneg hm]; linarith)
    rw [← he', abs_neg, abs_mul, abs_of_nonneg hm] at ht2
    have hR1 : |1 - y - Real.exp (-y)| ≤ B := by
      have hy1 : y ≤ 1 := by
        rw [hy, ← sq_abs x]
        have : m * |x| * ((1 + m) * |x|) ≤ (1/4) * (1/4) := mul_le_mul (by linarith) hs (by positivity) (by norm_num)
        nlinarith
      have := Real.abs_exp_sub_one_sub_id_le (x := -y) (by rw [abs_neg, abs_of_nonneg hy0]; exact hy1)
      rw [abs_sub_comm, show Real.exp (-y) - (1 - y) = Real.exp (-y) - 1 - -y by ring]
      refine this.trans ?_
      rw [neg_sq, hy, ← sq_abs x, hB]
      have : (m * (1 + m) * |x| ^ 2 / 2) ^ 2 = m * (1 + m) ^ 2 * |x| ^ 3 * (m * |x| / 4) := by ring
      rw [this]
      exact mul_le_of_le_one_right hB0 (by linarith)
    -- e - (1-y) D
    have hnum : ‖e - ((1 - y : ℝ) : ℂ) * D‖ ≤ 4 * B := by
      set R1 := e - (1 + Complex.I * ((-(m * x) : ℝ) : ℂ) + (Complex.I * ((-(m * x) : ℝ) : ℂ)) ^ 2 / 2) with hR1d
      set R2 := Complex.exp (Complex.I * x) - (1 + Complex.I * x + (Complex.I * x) ^ 2 / 2) with hR2d
      have hid : e - ((1 - y : ℝ) : ℂ) * D = R1 + ((1 - y : ℝ) : ℂ) * ((m:ℂ) * R2) + ((y * m * x : ℝ) : ℂ) * (-Complex.I) + ((y * m * x ^ 2 / 2 : ℝ) : ℂ) := by
        rw [hR1d, hR2d, hD, hy]
        push_cast
        linear_combination (norm := ring_nf) 0
        rw [Complex.I_sq]; ring
      rw [hid]
      have n1 : ‖R1‖ ≤ (m * |x|) ^ 3 := ht2
      have n2 : ‖((1 - y : ℝ) : ℂ) * ((m:ℂ) * R2)‖ ≤ m * |x| ^ 3 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hm, Real.norm_eq_abs]
        have hy2 : |1 - y| ≤ 1 := by
          have hy1 : y ≤ 1 := by
            rw [hy, ← sq_abs x]
            have : m * |x| * ((1 + m) * |x|) ≤ (1/4) * (1/4) := mul_le_mul (by linarith) hs (by positivity) (by norm_num)
            nlinarith
          rw [abs_le]; constructor <;> linarith
        calc |1 - y| * (m * ‖R2‖) ≤ 1 * (m * |x| ^ 3) := mul_le_mul hy2 (mul_le_mul_of_nonneg_left ht1 hm) (by positivity) zero_le_one
          _ = _ := one_mul _
      have n3 : ‖((y * m * x : ℝ) : ℂ) * (-Complex.I)‖ ≤ B := by
        rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hy0, abs_of_nonneg hm, hy, hB, ← sq_abs x]
        have : m * (1 + m) * |x| ^ 2 / 2 * m * |x| = (m * (1 + m) * |x| ^ 3) * (m / 2) := by ring
        have h2 : m * (1 + m) ^ 2 * |x| ^ 3 = (m * (1 + m) * |x| ^ 3) * (1 + m) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have n4 : ‖((y * m * x ^ 2 / 2 : ℝ) : ℂ)‖ ≤ B := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), hy, hB, ← sq_abs x]
        have : m * (1 + m) * |x| ^ 2 / 2 * m * |x| ^ 2 / 2 = (m * (1 + m) * |x| ^ 3) * (m * |x| / 4) := by ring
        have h2 : m * (1 + m) ^ 2 * |x| ^ 3 = (m * (1 + m) * |x| ^ 3) * (1 + m) := by ring
        rw [this, h2]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have k1 : (m * |x|) ^ 3 + m * |x| ^ 3 ≤ 2 * B := by
        have e1 : (m * |x|) ^ 3 = m * |x| ^ 3 * m ^ 2 := by ring
        have e2 : B = m * |x| ^ 3 * (1 + m) ^ 2 := by rw [hB]; ring
        rw [e1, e2]
        have : 0 ≤ m * |x| ^ 3 := by positivity
        nlinarith
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add ((norm_add₃_le)) le_rfl).trans ?_
      linarith
    have hfin : D⁻¹ * e - ((Real.exp (-y) : ℝ) : ℂ) = D⁻¹ * (e - ((1 - y : ℝ) : ℂ) * D) + ((1 - y - Real.exp (-y) : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [hfin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have : ‖D‖⁻¹ * ‖e - ((1 - y : ℝ) : ℂ) * D‖ ≤ 1 * (4 * B) := mul_le_mul (inv_le_one_of_one_le₀ hD1) hnum (norm_nonneg _) zero_le_one
    linarith
  · have hs' := not_le.1 hs
    have t1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
    have t2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(m * x))
    rw [← he', Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hm] at t2
    rw [Real.norm_eq_abs] at t1
    have hfin : D⁻¹ * e - ((Real.exp (-y) : ℝ) : ℂ) = D⁻¹ * ((e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1)) + ((1 - Real.exp (-y) : ℝ) : ℂ) := by
      have : (e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1) = e - D := by rw [hD]; ring
      rw [this]; push_cast; field_simp; ring
    rw [hfin]
    refine (norm_add_le _ _).trans ?_
    have hn : ‖(e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ≤ 2 * (m * |x|) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
      have := mul_le_mul_of_nonneg_left t1 hm
      linarith
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have a1 := Real.add_one_le_exp (-y)
    have a2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - Real.exp (-y))]
    have b1 : ‖D‖⁻¹ * ‖(e - 1) + (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ ≤ 1 * (2 * (m * |x|)) :=
      mul_le_mul (inv_le_one_of_one_le₀ hD1) hn (norm_nonneg _) zero_le_one
    have w1 : 1 ≤ 4 * w := by linarith
    have w2 : 1 ≤ (4 * w) ^ 2 := one_le_pow₀ w1
    have c1 : m * |x| ≤ 16 * B := by
      have : 16 * B = m * |x| * (4 * w) ^ 2 := by rw [hB, hw]; ring
      rw [this]; exact le_mul_of_one_le_right (by positivity) w2
    have c2 : y ≤ 2 * B := by
      have e1 : 2 * B = y * (4 * w) := by rw [hB, hy, hw, ← sq_abs x]; ring
      rw [e1]; exact le_mul_of_one_le_right hy0 w1
    linarith

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### parameters -/

/-- `s = π/√(6n)` -/
noncomputable def ss (n : ℕ) : ℝ := Real.sqrt (2 * κ / n)
noncomputable def mk (n i : ℕ) : ℝ := bm (ss n * (i + 1))
noncomputable def rk (n i : ℕ) : ℝ := br (ss n * (i + 1))
noncomputable def τ (n : ℕ) : ℝ := Real.sqrt (ss n ^ 3 / (4 * κ))
noncomputable def mu (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) * mk n i
noncomputable def V (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * rk n i
noncomputable def T3 (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 3 * (mk n i * (1 + mk n i) ^ 2)
noncomputable def Uu (n : ℕ) : ℝ := ss n * n

lemma κ_bd : 82/100 ≤ κ ∧ κ ≤ 83/100 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  unfold κ
  constructor <;> nlinarith

section good
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma n_pos : (1000:ℝ) ≤ n := by exact_mod_cast hn
lemma s_sq : ss n ^ 2 = 2 * κ / n := Real.sq_sqrt (by have := κ_pos; have := n_pos hn; positivity)
lemma s_pos : 0 < ss n := Real.sqrt_pos.2 (by have := κ_pos; have := n_pos hn; positivity)
lemma s_sq_n : ss n ^ 2 * n = 2 * κ := by rw [s_sq hn]; have := n_pos hn; field_simp
lemma s_le : ss n ≤ 1 / 20 := by
  have h := s_sq_n hn
  have h0 := n_pos hn
  have hk := κ_bd
  refine le_of_sq_le_sq ?_ (by norm_num)
  by_contra hc
  have := not_le.1 hc
  nlinarith
lemma inv_n_le : 1 / (n:ℝ) ≤ ss n ^ 2 := by
  have h0 := n_pos hn
  rw [div_le_iff₀ (by linarith)]
  have := s_sq_n hn
  have := κ_bd
  linarith

lemma U_sq : Uu n ^ 2 = 2 * κ * n := by
  unfold Uu
  rw [mul_pow, ← s_sq_n hn]; ring
lemma U_pos : 8 ≤ Uu n := by
  have h := U_sq hn
  have h0 := n_pos hn
  have hk := κ_bd
  have hs := s_pos hn
  have : 0 ≤ Uu n := by unfold Uu; positivity
  nlinarith

lemma U_exp : Uu n ^ 2 * Real.exp (-Uu n) ≤ 15 / n := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have hk := κ_bd
  have h1 := Real.pow_div_factorial_le_exp (Uu n) (by linarith) 4
  have h2 : Real.exp (-Uu n) * Real.exp (Uu n) = 1 := by rw [← Real.exp_add]; simp
  norm_num [Nat.factorial] at h1
  have hE := Real.exp_pos (-Uu n)
  rw [le_div_iff₀ (by linarith)]
  have h3 : Uu n ^ 4 * Real.exp (-Uu n) ≤ 24 := by nlinarith
  have h4 := U_sq hn
  have h5 : Uu n ^ 4 * Real.exp (-Uu n) = Uu n ^ 2 * Real.exp (-Uu n) * (2 * κ * n) := by rw [← h4]; ring
  rw [h5] at h3
  have h6 : 0 ≤ Uu n ^ 2 * Real.exp (-Uu n) * n := by positivity
  nlinarith

/-- `∫ h1` up to `U` -/
lemma Ih_bd : |Ih (Uu n) - 2 * κ| ≤ 200 * ss n ^ 2 := by
  have h0 := n_pos hn
  have hU := U_pos hn
  have hE := Real.exp_pos (-Uu n)
  have hq1 := U_exp hn
  have h2 := inv_n_le hn
  have h3 : (15:ℝ) / n = 15 * (1 / n) := by ring
  have h4 : Uu n ^ 2 * Real.exp (-Uu n) ≤ 15 * ss n ^ 2 := by linarith
  have h5 : Real.exp (-Uu n) ≤ Uu n ^ 2 * Real.exp (-Uu n) := le_mul_of_one_le_left hE.le (one_le_pow₀ (by linarith))
  have h6 : Uu n * Real.exp (-Uu n) ≤ Uu n ^ 2 * Real.exp (-Uu n) := mul_le_mul_of_nonneg_right (by nlinarith) hE.le
  have hD : Dd 0 (Uu n) = ∫ v in (0:ℝ)..(Uu n), g v := by unfold Dd; simp
  have ht := g_tail (Uu n)
  have ht2 := ht.2 (by linarith)
  have hg1 : Uu n * g (Uu n) ≤ 15 * ss n ^ 2 := (mul_le_mul_of_nonneg_left (g_le _) (by linarith)).trans (h6.trans h4)
  have hg0 : 0 ≤ Uu n * g (Uu n) := mul_nonneg (by linarith) (g_nonneg _)
  rw [Ih_eq _ (by linarith), hD]
  have hi : |∫ u in (Uu n)..(2 * Uu n), h1 u| ≤ 30 * ss n ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * (Uu n * Real.exp (-Uu n))) fun u hu => ?_).trans ?_
    · rw [Set.uIoc_of_le (by linarith)] at hu
      rw [Real.norm_of_nonneg (h1_pos u).le]
      refine le_trans (h1_anti (show (0:ℝ) ≤ Uu n by linarith) (show (0:ℝ) ≤ u by linarith [hu.1]) hu.1.le) ?_
      exact h1_decay _ (by linarith)
    · rw [abs_of_pos (by linarith)]
      have : 2 * (Uu n * Real.exp (-Uu n)) * (2 * Uu n - Uu n) = 2 * (Uu n ^ 2 * Real.exp (-Uu n)) := by ring
      rw [this]; linarith
  have hi' := abs_le.1 hi
  rw [abs_le]
  constructor <;> linarith [ht.1]

lemma Uh1 : 0 ≤ Uu n * h1 (Uu n) ∧ Uu n * h1 (Uu n) ≤ 30 * ss n ^ 2 := by
  have hU := U_pos hn
  refine ⟨mul_nonneg (by linarith) (h1_pos _).le, ?_⟩
  have h1' := h1_decay (Uu n) (by linarith)
  have h2 := U_exp hn
  have h3 := inv_n_le hn
  have : (15:ℝ) / n = 15 * (1 / n) := by ring
  calc Uu n * h1 (Uu n) ≤ Uu n * (2 * (Uu n * Real.exp (-Uu n))) := mul_le_mul_of_nonneg_left h1' (by linarith)
    _ = 2 * (Uu n ^ 2 * Real.exp (-Uu n)) := by ring
    _ ≤ _ := by linarith

omit hn in
lemma anti_beta (h : ℝ → ℝ) (ha : AntitoneOn h (Set.Ici 0)) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |h y - h x| ≤ -h y - -h x := by
  have := ha (show x ∈ Set.Ici 0 from hx) (show y ∈ Set.Ici 0 from hx.trans hxy) hxy
  rw [abs_of_nonpos (by linarith)]; linarith

lemma mu_bd : |mu n - n| ≤ 12 / ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have h := riemann h1 (fun u => -h1 u) h1_cont (anti_beta h1 h1_anti) (ss n) hs n
  have hU : ss n * n = Uu n := rfl
  beta_reduce at h
  rw [hU] at h
  have hI := Ih_bd hn
  have e1 : ∑ i ∈ range n, ss n * h1 (ss n * (i + 1)) = ss n ^ 2 * mu n := by
    unfold mu mk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h1_bm _ (by positivity)]; ring
  have e2 : (∫ u in (0:ℝ)..(Uu n), h1 u) = Ih (Uu n) := rfl
  rw [e1, e2, h1_zero] at h
  have hb : ss n * (-h1 (Uu n) - -1) ≤ ss n * 1 := mul_le_mul_of_nonneg_left (by linarith [h1_pos (Uu n)]) hs.le
  have h5 := s_sq_n hn
  have hss : 200 * ss n ^ 2 ≤ 10 * ss n := by nlinarith only [hs, hsl]
  have key : |ss n * (ss n * (mu n - n))| ≤ ss n * 12 := by
    have e : ss n * (ss n * (mu n - n)) = ss n ^ 2 * mu n - 2 * κ := by rw [← h5]; ring
    rw [e]
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hI
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hb, hss, hs]
  rw [abs_mul, abs_of_pos hs] at key
  have key2 := le_of_mul_le_mul_left key hs
  rw [abs_mul, abs_of_pos hs] at key2
  rw [le_div_iff₀ hs]; linarith

lemma V_bd : |ss n ^ 3 * V n / (4 * κ) - 1| ≤ 10 * ss n := by
  have hs := s_pos hn
  have hsl := s_le hn
  have hk := κ_bd
  have hκ := κ_pos
  have h := riemann h2 (fun u => -h2 u) h2_cont (anti_beta h2 h2_anti) (ss n) hs n
  have hU : ss n * n = Uu n := rfl
  beta_reduce at h
  rw [hU] at h
  have hI := Ih_bd hn
  have hUh := Uh1 hn
  have hU8 := U_pos hn
  have e1 : ∑ i ∈ range n, ss n * h2 (ss n * (i + 1)) = ss n ^ 3 * V n := by
    unfold V rk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h2_br _ (by positivity)]; ring
  have h20 : h2 0 = 1 := by unfold h2; rw [h1_zero]; simp
  rw [e1, Ih2 _ (by linarith), h20] at h
  have hb : ss n * (-h2 (Uu n) - -1) ≤ ss n * 1 := mul_le_mul_of_nonneg_left (by linarith [h2_pos (Uu n)]) hs.le
  have hss : 430 * ss n ^ 2 ≤ 22 * ss n := by nlinarith only [hs, hsl]
  have key : |ss n ^ 3 * V n - 4 * κ| ≤ 23 * ss n := by
    have a1 := abs_le.1 h
    have a2 := abs_le.1 hI
    rw [abs_le]
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hb, hss, hs, hUh.1, hUh.2]
  rw [show ss n ^ 3 * V n / (4 * κ) - 1 = (ss n ^ 3 * V n - 4 * κ) / (4 * κ) by rw [sub_div, div_self (by positivity)], abs_div,
    abs_of_pos (by positivity : 0 < 4 * κ), div_le_iff₀ (by positivity)]
  refine key.trans ?_
  have : ss n * (82/100) ≤ ss n * κ := mul_le_mul_of_nonneg_left hk.1 hs.le
  linarith only [this, hs]

omit hn in
lemma t3_le (u : ℝ) (hu : 0 < u) : u ^ 3 * (bm u * (1 + bm u) ^ 2) ≤ 400 * Real.exp (-u / 4) := by
  have hb := bm_pos u hu
  have h0 := em_pos u hu
  have e : u ^ 3 * (bm u * (1 + bm u) ^ 2) = h2 u * (u + h1 u) := by
    rw [h2_br u hu, h1_bm u hu]; unfold br bm; field_simp
  rw [e]
  have hE := Real.exp_pos (-u/4)
  have a1 := h1_le u hu.le
  have a2 := h2_le u hu.le
  have a3 := h2_pos u
  by_cases hc : u ≤ 1
  · have : Real.exp (-u/4) ≥ 1 - 1/4 := by have := Real.add_one_le_exp (-u/4); linarith
    have : h2 u * (u + h1 u) ≤ 1 * 2 := mul_le_mul a2 (by linarith) (by linarith [h1_pos u]) zero_le_one
    linarith
  · have hc' := not_le.1 hc
    have d1 := h1_decay u hc'.le
    have hh2 : h2 u ≤ 4 * u ^ 2 * Real.exp (-u) := by
      unfold h2
      have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
      have hp := h1_pos u
      calc h1 u ^ 2 * Real.exp u ≤ (2 * (u * Real.exp (-u))) ^ 2 * Real.exp u :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le d1 2) (Real.exp_pos u).le
        _ = 4 * u ^ 2 * Real.exp (-u) * (Real.exp (-u) * Real.exp u) := by ring
        _ = _ := by rw [h3, mul_one]
    have hp3 := Real.pow_div_factorial_le_exp (u/2) (by positivity) 3
    norm_num [Nat.factorial] at hp3
    have hE2 : Real.exp (-u) * Real.exp (u/2) ≤ Real.exp (-u/4) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have hu3 : u ^ 3 ≤ 48 * Real.exp (u/2) := by rw [div_pow] at hp3; linarith
    calc h2 u * (u + h1 u) ≤ (4 * u ^ 2 * Real.exp (-u)) * (2 * u) := mul_le_mul hh2 (by linarith) (by linarith [h1_pos u]) (by positivity)
      _ = 8 * u ^ 3 * Real.exp (-u) := by ring
      _ ≤ 8 * (48 * Real.exp (u/2)) * Real.exp (-u) := by
          have := Real.exp_pos (-u)
          gcongr
      _ = 384 * (Real.exp (-u) * Real.exp (u/2)) := by ring
      _ ≤ _ := by nlinarith

lemma T3_bd : ss n ^ 4 * T3 n ≤ 1600 := by
  have hs := s_pos hn
  have h := sum_exp (ss n) hs n
  have e : ss n ^ 4 * T3 n ≤ 400 * (ss n * ∑ i ∈ range n, Real.exp (-(ss n * (i + 1)) / 4)) := by
    unfold T3 mk
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := t3_le (ss n * (i + 1)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left this hs.le
    calc ss n ^ 4 * (((i:ℝ) + 1) ^ 3 * (bm (ss n * (i + 1)) * (1 + bm (ss n * (i + 1))) ^ 2)) =
        ss n * ((ss n * (i + 1)) ^ 3 * (bm (ss n * (i + 1)) * (1 + bm (ss n * (i + 1))) ^ 2)) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  linarith

lemma mk_pos (i : ℕ) : 0 < mk n i := bm_pos _ (by have := s_pos hn; positivity)
lemma T3_nonneg : 0 ≤ T3 n := sum_nonneg fun i _ => by have := mk_pos hn i; positivity

lemma tau_sq : τ n ^ 2 = ss n ^ 3 / (4 * κ) := Real.sq_sqrt (div_nonneg (pow_nonneg (s_pos hn).le 3) (by linarith [κ_pos]))
lemma tau_pos : 0 < τ n := Real.sqrt_pos.2 (div_pos (pow_pos (s_pos hn) 3) (by linarith [κ_pos]))

lemma mu_tau : ((mu n - n) * τ n) ^ 2 ≤ 100 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h2 : (mu n - n) ^ 2 ≤ (12 / ss n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mu_bd hn) 2
  rw [mul_pow, tau_sq hn]
  calc (mu n - n) ^ 2 * (ss n ^ 3 / (4 * κ)) ≤ (12 / ss n) ^ 2 * (ss n ^ 3 / (4 * κ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 36 * ss n / κ := by field_simp; norm_num
    _ ≤ 100 * ss n := by rw [div_le_iff₀ hκ]; nlinarith

lemma T3_tau : (T3 n * τ n ^ 3) ^ 2 ≤ 10 ^ 8 * ss n := by
  have hs := s_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h1 : T3 n ≤ 1600 / ss n ^ 4 := by
    rw [le_div_iff₀ (by positivity)]; linarith [T3_bd hn]
  have h2 : T3 n ^ 2 ≤ (1600 / ss n ^ 4) ^ 2 := pow_le_pow_left₀ (T3_nonneg hn) h1 2
  have hκ3 : (1:ℝ)/2 ≤ κ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82/100) hk.1 3
    norm_num at this ⊢; linarith
  calc (T3 n * τ n ^ 3) ^ 2 = T3 n ^ 2 * (τ n ^ 2) ^ 3 := by ring
    _ ≤ (1600 / ss n ^ 4) ^ 2 * (ss n ^ 3 / (4 * κ)) ^ 3 := by rw [tau_sq hn]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 40000 * ss n / κ ^ 3 := by field_simp; norm_num
    _ ≤ 10 ^ 8 * ss n := by rw [div_le_iff₀ (by positivity)]; nlinarith

end good

lemma s_tendsto : Tendsto ss atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * κ * (1 / (n:ℝ))) atTop (𝓝 (2 * κ * 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_mul _
  have := (Real.continuous_sqrt.tendsto _).comp h
  rw [mul_zero, Real.sqrt_zero] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]
  unfold ss
  congr 1
  ring

lemma of_sq_le (f : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, f n ^ 2 ≤ C * ss n) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.sqrt (C * ss n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (s_tendsto.const_mul C)
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h] with n hn
  exact Real.abs_le_sqrt hn

lemma good_ev : ∀ᶠ n : ℕ in atTop, 1000 ≤ n := eventually_ge_atTop 1000

lemma Vtau_lim : Tendsto (fun n => V n * τ n ^ 2) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := s_tendsto.const_mul 10
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [good_ev] with n hn
  rw [tau_sq hn, Real.norm_eq_abs, show V n * (ss n ^ 3 / (4 * κ)) = ss n ^ 3 * V n / (4 * κ) by ring]
  exact V_bd hn

/-! ### the characteristic function -/

noncomputable def Φ (n : ℕ) (θ : ℝ) : ℂ := ∏ i ∈ range n, Ge (mk n i) (((i:ℝ) + 1) * θ)
noncomputable def Ψ (n : ℕ) (t : ℝ) : ℂ := Φ n (τ n * t) * Complex.exp (-(Complex.I * (n * (τ n * t) : ℝ)))

lemma Ge_cont (m : ℝ) (hm : 0 ≤ m) : Continuous (Ge m) := by
  unfold Ge
  refine Continuous.inv₀ (by fun_prop) fun x h => ?_
  have := De_ge m x hm
  rw [h, norm_zero] at this; linarith

lemma mk_nonneg (n i : ℕ) : 0 ≤ mk n i := by
  unfold mk bm
  refine one_div_nonneg.2 (sub_nonneg.2 (Real.one_le_exp ?_))
  have : 0 ≤ ss n := Real.sqrt_nonneg _
  positivity

lemma Φ_cont (n : ℕ) : Continuous (Φ n) := by
  unfold Φ
  exact continuous_finsetProd _ fun i _ => (Ge_cont _ (mk_nonneg n i)).comp (by fun_prop)
lemma Ψ_cont (n : ℕ) : Continuous (Ψ n) := by unfold Ψ; have := Φ_cont n; fun_prop

lemma clt (t : ℝ) : Tendsto (fun n => Ψ n t) atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
  set A : ℕ → ℂ := fun n => ∏ i ∈ range n, (Ge (mk n i) (((i:ℝ) + 1) * (τ n * t)) *
      Complex.exp (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))) with hA
  set Bb : ℕ → ℂ := fun n => ∏ i ∈ range n, ((Real.exp (-(mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ) with hB
  have hBe : ∀ n, Bb n = ((Real.exp (-(V n * τ n ^ 2 * (t ^ 2 / 2))) : ℝ) : ℂ) := by
    intro n
    simp only [hB]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, sum_neg_distrib]
    congr 3
    unfold V
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold rk br mk; ring
  have hBl : Tendsto Bb atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
    have := ((Vtau_lim.mul_const (t ^ 2 / 2)).neg.rexp)
    rw [one_mul] at this
    exact ((Complex.continuous_ofReal.tendsto _).comp this).congr fun n => (hBe n).symm
  have hAB : Tendsto (fun n => A n - Bb n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => T3 n * τ n ^ 3) atTop (𝓝 0) :=
      of_sq_le _ (10 ^ 8) (good_ev.mono fun n hn => T3_tau hn)
    have h := h0.const_mul (40 * |t| ^ 3)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [good_ev] with n hn
    have hτ := tau_pos hn
    refine (prod_diff n _ _ (fun i => ?_) (fun i => ?_)).trans ?_
    · rw [norm_mul]
      have e1 : ‖Complex.exp (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))‖ = 1 := by
        rw [← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
      rw [e1, mul_one]
      exact Ge_le _ _ (mk_nonneg n i)
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hm := mk_nonneg n i
      have : 0 ≤ mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2 := by positivity
      linarith
    · have hterm : ∀ i ∈ range n, ‖Ge (mk n i) (((i:ℝ) + 1) * (τ n * t)) *
          Complex.exp (-(Complex.I * (mk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ))) -
          ((Real.exp (-(mk n i * (1 + mk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
          40 * |t| ^ 3 * (((i:ℝ) + 1) ^ 3 * (mk n i * (1 + mk n i) ^ 2) * τ n ^ 3) := by
        intro i _
        refine (Ge_factor _ (mk_nonneg n i) _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
        ring
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← mul_sum, ← sum_mul]; rfl
  have hph : Tendsto (fun n => Complex.exp (Complex.I * ((mu n - n) * τ n * t : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => (mu n - n) * τ n) atTop (𝓝 0) := of_sq_le _ 100 (good_ev.mono fun n hn => mu_tau hn)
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
  have : ∑ i ∈ range n, mk n i * (((i:ℝ) + 1) * (τ n * t)) = mu n * (τ n * t) := by
    unfold mu; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [this]; push_cast; ring

/-! ### decay -/

lemma r_window (u : ℝ) (h1 : 1 ≤ u) (h2 : u ≤ 2) : 15/100 ≤ bm u * (1 + bm u) ∧ bm u * (1 + bm u) ≤ 1 := by
  have e1 := Real.exp_one_lt_d9
  have e2 := Real.exp_one_gt_d9
  have a1 : Real.exp 1 ≤ Real.exp u := Real.exp_le_exp.2 h1
  have a2 : Real.exp u ≤ Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith)
  have a3 : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
  set x := Real.exp u with hx
  have hx0 : 0 < x - 1 := by linarith
  have e : bm u * (1 + bm u) = x / (x - 1) ^ 2 := by unfold bm; rw [← hx]; field_simp; ring
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_one (by positivity)]; nlinarith

noncomputable def a0 (n : ℕ) : ℕ := ⌈1 / ss n⌉₊
noncomputable def mm (n : ℕ) : ℕ := ⌊1 / ss n⌋₊

section good2
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma mm_bd : 1 / (2 * ss n) ≤ mm n ∧ (mm n : ℝ) * ss n ≤ 1 ∧ 4 ≤ mm n := by
  have hs := s_pos hn
  have h6 := s_le hn
  have h1 : (mm n : ℝ) ≤ 1 / ss n := Nat.floor_le (by positivity)
  have h2 : 1 / ss n < mm n + 1 := Nat.lt_floor_add_one _
  have h3 : 20 ≤ 1 / ss n := by rw [le_div_iff₀ hs]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1 / (2 * ss n) = 1 / ss n / 2 by field_simp]; linarith
  · rwa [le_div_iff₀ hs] at h1
  · exact Nat.le_floor (by push_cast; linarith)

lemma a0_bd : 1 ≤ a0 n * ss n ∧ a0 n * ss n ≤ 1 + ss n ∧ 1 ≤ a0 n := by
  have hs := s_pos hn
  have h1 : 1 / ss n ≤ a0 n := Nat.le_ceil _
  have h2 : (a0 n : ℝ) < 1 / ss n + 1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hs] at h1
  · have := mul_lt_mul_of_pos_right h2 hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at this
    exact this.le
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'

lemma win (j : ℕ) (hj : j < mm n) : a0 n - 1 + j < n ∧ 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ∧ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ 2 := by
  have hs := s_pos hn
  obtain ⟨b1, b2, b3⟩ := a0_bd hn
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hj' : (j:ℝ) + 1 ≤ mm n := by exact_mod_cast hj
  have e : (((a0 n - 1 + j : ℕ) : ℝ) + 1) = a0 n + j := by
    rw [Nat.cast_add, Nat.cast_sub b3]; push_cast; ring
  have u1 : 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) := by
    rw [e]; have : 0 ≤ ss n * (j:ℝ) := by positivity
    nlinarith
  have u2 : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ 2 := by
    rw [e]; nlinarith
  refine ⟨?_, u1, u2⟩
  have hU := U_pos hn
  have : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ ss n * n := by
    have : ss n * n = Uu n := rfl
    linarith
  have := le_of_mul_le_mul_left this hs
  have h3 : (((a0 n - 1 + j : ℕ) : ℝ)) + 1 ≤ n := this
  have : a0 n - 1 + j + 1 ≤ n := by exact_mod_cast h3
  omega

lemma Φ_win (θ : ℝ) : ‖Φ n θ‖ ≤ Real.exp (-(3/100 * ∑ j ∈ range (mm n), (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) := by
  set W := (range (mm n)).map ⟨fun j => a0 n - 1 + j, fun a b h => by simpa using h⟩ with hW
  have hsub : W ⊆ range n := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
    exact mem_range.2 (win hn j (mem_range.1 hj)).1
  unfold Φ
  rw [norm_prod, ← prod_sdiff hsub]
  have h1 : ∏ i ∈ range n \ W, ‖Ge (mk n i) (((i:ℝ) + 1) * θ)‖ ≤ 1 := prod_le_one (fun _ _ => norm_nonneg _) fun i _ => Ge_le _ _ (mk_nonneg n i)
  have h2 : ∏ i ∈ W, ‖Ge (mk n i) (((i:ℝ) + 1) * θ)‖ ≤ Real.exp (-(3/100 * ∑ j ∈ range (mm n), (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) := by
    rw [hW, prod_map, mul_sum, ← sum_neg_distrib, Real.exp_sum]
    refine prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
    obtain ⟨_, u1, u2⟩ := win hn j (mem_range.1 hj)
    obtain ⟨v1, v2⟩ := r_window _ u1 u2
    refine (Ge_decay (mk n (a0 n - 1 + j)) _ (15/100) (mk_nonneg n _) v1 v2).trans (le_of_eq ?_)
    show Real.exp (-(15/100/5 * (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) = Real.exp (-(3/100 * (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ))))
    congr 2; norm_num
  calc _ ≤ 1 * Real.exp (-(3/100 * ∑ j ∈ range (mm n), (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) :=
        mul_le_mul h1 h2 (prod_nonneg fun _ _ => norm_nonneg _) zero_le_one
    _ = _ := one_mul _

omit hn in
lemma one_sub_cos (x : ℝ) (hx : |x| ≤ π) : x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  have : (1:ℝ)/5 ≤ 2 / π ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  nlinarith [sq_nonneg x]

lemma nearB (θ : ℝ) (hθ : |θ| ≤ ss n) : ‖Φ n θ‖ ≤ Real.exp (-(1/2000 * (θ / τ n) ^ 2)) := by
  have hs := s_pos hn
  have hκ := κ_pos
  have hk := κ_bd
  refine (Φ_win hn θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hterm : ∀ j ∈ range (mm n), (1 / ss n * θ) ^ 2 / 5 ≤ 1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ) := by
    intro j hj
    obtain ⟨_, u1, u2⟩ := win hn j (mem_range.1 hj)
    set y := (((a0 n - 1 + j : ℕ) : ℝ) + 1) with hy
    have hy0 : 0 < y := by positivity
    have y1 : 1 / ss n ≤ y := by rw [div_le_iff₀ hs]; linarith
    have hx : |y * θ| ≤ π := by
      rw [abs_mul, abs_of_pos hy0]
      have : y * |θ| ≤ y * ss n := mul_le_mul_of_nonneg_left hθ hy0.le
      linarith [Real.pi_gt_three]
    refine le_trans ?_ (one_sub_cos _ hx)
    have : (1 / ss n) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) y1 2
    rw [mul_pow, mul_pow]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg θ)
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have e : (θ / τ n) ^ 2 = 4 * κ * θ ^ 2 / ss n ^ 3 := by rw [div_pow, tau_sq hn]; field_simp
  have hmain : 1/2000 * (θ / τ n) ^ 2 ≤ 3/100 * (1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5)) := by
    rw [e]
    have e2 : 3/100 * (1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5)) = 3/1000 * (θ ^ 2 / ss n ^ 3) := by field_simp; ring
    have e3 : 1/2000 * (4 * κ * θ ^ 2 / ss n ^ 3) = 4 * κ/2000 * (θ ^ 2 / ss n ^ 3) := by ring
    rw [e2, e3]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : 1 / (2 * ss n) * ((1 / ss n * θ) ^ 2 / 5) ≤ (mm n : ℝ) * ((1 / ss n * θ) ^ 2 / 5) := mul_le_mul_of_nonneg_right m1 (by positivity)
  linarith

omit hn in
lemma pair (a b : ℝ) : (1 - Real.cos (b - a)) / 2 ≤ (1 - Real.cos a) + (1 - Real.cos b) := by
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b, sq_nonneg (Real.sin a + Real.sin b),
    sq_nonneg (Real.cos a + Real.cos b - 2), sq_nonneg (Real.sin a - Real.sin b), sq_nonneg (Real.cos a - Real.cos b)]

omit hn in
lemma shifted (m h a : ℕ) (hh : h ≤ m) (θ : ℝ) :
    ((m - h : ℕ) : ℝ) * ((1 - Real.cos (h * θ)) / 4) ≤ ∑ j ∈ range m, (1 - Real.cos ((((a + j : ℕ) : ℝ) + 1) * θ)) := by
  set f : ℕ → ℝ := fun j => 1 - Real.cos ((((a + j : ℕ) : ℝ) + 1) * θ) with hf
  have f0 : ∀ j, 0 ≤ f j := fun j => sub_nonneg.2 (Real.cos_le_one _)
  have h1 : ∑ j ∈ range (m - h), f j ≤ ∑ j ∈ range m, f j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => f0 i
  have h2 : ∑ j ∈ range (m - h), f (h + j) ≤ ∑ j ∈ range m, f j := by
    have := sum_range_add_sum_Ico f hh
    rw [sum_Ico_eq_sum_range] at this
    have h3 : 0 ≤ ∑ j ∈ range h, f j := sum_nonneg fun i _ => f0 i
    linarith
  have h3 : ∑ j ∈ range (m - h), (1 - Real.cos (h * θ)) / 2 ≤ ∑ j ∈ range (m - h), (f j + f (h + j)) := by
    refine sum_le_sum fun j _ => ?_
    have := pair ((((a + j : ℕ) : ℝ) + 1) * θ) ((((a + (h + j) : ℕ) : ℝ) + 1) * θ)
    rw [show (((a + (h + j) : ℕ) : ℝ) + 1) * θ - (((a + j : ℕ) : ℝ) + 1) * θ = h * θ by push_cast; ring] at this
    exact this
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib] at h3
  show _ ≤ ∑ j ∈ range m, f j
  linarith

omit hn in
lemma cos_mid (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ π + 1) : Real.cos x ≤ 3/5 := by
  have hp := Real.pi_gt_three
  by_cases hc : x ≤ π
  · have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hc h1
    have := Real.cos_one_le
    linarith
  · have hc' := not_le.1 hc
    have : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith

lemma farB' (θ : ℝ) (h0 : ss n ≤ θ) (hpi : θ ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (100000 * ss n))) := by
  have hs := s_pos hn
  have hθ : 0 < θ := by linarith
  refine (Φ_win hn θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  set m := mm n with hm
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast m3
  have key : (m:ℝ) / 1440 ≤ ∑ j ∈ range m, (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)) := by
    by_cases hc : (m:ℝ) * θ ≤ 2
    · refine le_trans ?_ (shifted m (m/2) (a0 n - 1) (Nat.div_le_self _ _) θ)
      have d1 : 3 * (m/2) ≥ m := by omega
      have d2 : 2 * (m - m/2) ≥ m := by omega
      have d3 : 2 * (m/2) ≤ m := by omega
      have e1 : (m:ℝ)/3 ≤ ((m/2 : ℕ) : ℝ) := by
        have : (m:ℝ) ≤ 3 * ((m/2 : ℕ) : ℝ) := by exact_mod_cast d1
        linarith
      have e2 : (m:ℝ)/2 ≤ ((m - m/2 : ℕ) : ℝ) := by
        have : (m:ℝ) ≤ 2 * ((m - m/2 : ℕ) : ℝ) := by exact_mod_cast d2
        linarith
      have e3 : ((m/2 : ℕ) : ℝ) ≤ m / 2 := by
        have : 2 * ((m/2 : ℕ) : ℝ) ≤ m := by exact_mod_cast d3
        linarith
      have hx : |((m/2 : ℕ) : ℝ) * θ| ≤ π := by
        rw [abs_of_nonneg (by positivity)]
        have : ((m/2 : ℕ) : ℝ) * θ ≤ m / 2 * θ := mul_le_mul_of_nonneg_right e3 hθ.le
        linarith [Real.pi_gt_three]
      have hcos := one_sub_cos _ hx
      have hmt : 1 / 2 ≤ m * θ := by
        calc (1:ℝ) / 2 = 1 / (2 * ss n) * ss n := by field_simp
          _ ≤ m * θ := mul_le_mul m1 h0 hs.le (by positivity)
      have hh : 1 / 6 ≤ ((m/2 : ℕ) : ℝ) * θ := by
        calc (1:ℝ) / 6 ≤ m * θ / 3 := by linarith
          _ = m / 3 * θ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e1 hθ.le
      have hsq : ((1:ℝ) / 6) ^ 2 ≤ (((m/2 : ℕ) : ℝ) * θ) ^ 2 := pow_le_pow_left₀ (by norm_num) hh 2
      have : ((1:ℝ) / 6) ^ 2 / 5 / 4 ≤ (1 - Real.cos (((m/2 : ℕ) : ℝ) * θ)) / 4 := by linarith
      calc (m:ℝ) / 1440 = (m:ℝ)/2 * (((1:ℝ) / 6) ^ 2 / 5 / 4) := by ring
        _ ≤ _ := mul_le_mul e2 this (by positivity) (by positivity)
    · have hc' := not_le.1 hc
      set h := ⌈1 / θ⌉₊ with hh
      have b1 : 1 / θ ≤ h := Nat.le_ceil _
      have b2 : (h:ℝ) < 1 / θ + 1 := Nat.ceil_lt_add_one (by positivity)
      have b3 : 1 / θ < m / 2 := by rw [div_lt_iff₀ hθ]; linarith
      have hhm : (h:ℝ) ≤ m := by linarith
      have hhm' : h ≤ m := by exact_mod_cast hhm
      refine le_trans ?_ (shifted m h (a0 n - 1) hhm' θ)
      have c1 : 1 ≤ h * θ := by rwa [div_le_iff₀ hθ] at b1
      have c2 : h * θ ≤ π + 1 := by
        have := mul_lt_mul_of_pos_right b2 hθ
        rw [add_mul, div_mul_cancel₀ _ hθ.ne', one_mul] at this
        linarith
      have c3 := cos_mid _ c1 c2
      rw [Nat.cast_sub hhm']
      have c4 : (m:ℝ)/4 ≤ m - h := by linarith
      have c5 : (1:ℝ)/10 ≤ (1 - Real.cos (h * θ)) / 4 := by linarith
      calc (m:ℝ) / 1440 ≤ (m:ℝ)/4 * (1/10) := by linarith
        _ ≤ _ := mul_le_mul c4 c5 (by norm_num) (by linarith)
  have h3 : 1 / (100000 * ss n) ≤ 3/100 * ((1 / (2 * ss n)) / 1440) := by
    have e : 3/100 * ((1 / (2 * ss n)) / 1440) = 3/288000 * (1 / ss n) := by field_simp; norm_num
    have e' : 1 / (100000 * ss n) = 1/100000 * (1 / ss n) := by field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

omit hn in
lemma Ge_conj (m x : ℝ) : Ge m (-x) = (starRingEnd ℂ) (Ge m x) := by
  unfold Ge
  rw [map_inv₀, map_sub, map_one, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 5; push_cast; ring

omit hn in
lemma Φ_neg (n : ℕ) (θ : ℝ) : ‖Φ n (-θ)‖ = ‖Φ n θ‖ := by
  have : Φ n (-θ) = (starRingEnd ℂ) (Φ n θ) := by
    unfold Φ
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [← Ge_conj]; congr 1; ring
  rw [this, Complex.norm_conj]

lemma farB (θ : ℝ) (h0 : ss n ≤ |θ|) (hpi : |θ| ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (100000 * ss n))) := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at h0 hpi; exact farB' hn θ h0 hpi
  · rw [abs_of_nonpos h] at h0 hpi
    rw [← Φ_neg]; exact farB' hn (-θ) h0 hpi

omit hn in
lemma Ψ_norm (n : ℕ) (t : ℝ) : ‖Ψ n t‖ = ‖Φ n (τ n * t)‖ := by
  unfold Ψ
  rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]

end good2

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

lemma far_small : ∀ᶠ n : ℕ in atTop, (1 + (π / τ n) ^ 2) * Real.exp (-(1 / (100000 * ss n))) ≤ 1 := by
  have h2 : Tendsto ss atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨s_tendsto, good_ev.mono fun n hn => s_pos hn⟩
  have hinv : Tendsto (fun n => 1 / ss n) atTop atTop := (tendsto_inv_nhdsGT_zero.comp h2).congr fun n => by simp [one_div]
  have hx : Tendsto (fun n : ℕ => 1 / ss n / 100000) atTop atTop := hinv.atTop_div_const (by norm_num)
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hx).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (50 * 100000 ^ 3) by positivity))
  filter_upwards [good_ev, h3] with n hn a2
  have hs := s_pos hn
  have hsl := s_le hn
  have hκ := κ_bd
  have hκ0 := κ_pos
  simp only [Function.comp] at a2
  have e0 : 1 / ss n / 100000 = 1 / (100000 * ss n) := by field_simp
  rw [e0] at a2
  set E := Real.exp (-(1 / (100000 * ss n))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : (1 / (100000 * ss n)) ^ 3 * E = E / ss n ^ 3 / 100000 ^ 3 := by field_simp
  rw [e1, div_lt_div_iff₀ (by positivity) (by positivity)] at a2
  have c5 : 1 + (π / τ n) ^ 2 ≤ 50 / ss n ^ 3 := by
    rw [div_pow, tau_sq hn, div_div_eq_mul_div, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    have hp : π ^ 2 ≤ 10 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have : ss n ^ 3 ≤ 1 := pow_le_one₀ hs.le (by linarith)
    nlinarith
  calc (1 + (π / τ n) ^ 2) * E ≤ 50 / ss n ^ 3 * E := mul_le_mul_of_nonneg_right c5 hE0.le
    _ = 50 * (E / ss n ^ 3) := by ring
    _ ≤ 1 := by
        have : E / ss n ^ 3 * (50 * 100000 ^ 3) < 1 * 100000 ^ 3 := by linarith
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
    rw [tau_sq hn, div_le_iff₀ (by linarith [κ_pos])]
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

lemma Kk_bound : ∀ᶠ n : ℕ in atTop, ∀ t, ‖Kk n t‖ ≤ Real.exp (-(1/2000) * t ^ 2) + (1 + t ^ 2)⁻¹ := by
  filter_upwards [good_ev, far_small] with n hn hf t
  have hτ := tau_pos hn
  have hs := s_pos hn
  unfold Kk
  by_cases ht : t ∈ Set.Ioc (-(π / τ n)) (π / τ n)
  · rw [Set.indicator_of_mem ht, Ψ_norm]
    have ht' : |t| ≤ π / τ n := abs_le.2 ⟨ht.1.le, ht.2⟩
    by_cases hc : |τ n * t| ≤ ss n
    · have h := nearB hn _ hc
      rw [mul_div_cancel_left₀ _ hτ.ne'] at h
      rw [neg_mul]
      have : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      linarith
    · have hpi : |τ n * t| ≤ π := by
        rw [abs_mul, abs_of_pos hτ]
        rwa [le_div_iff₀ hτ, mul_comm] at ht'
      have h := farB hn _ (not_le.1 hc).le hpi
      have h2 : Real.exp (-(1 / (100000 * ss n))) ≤ (1 + t ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        have : t ^ 2 ≤ (π / τ n) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
        have := Real.exp_pos (-(1 / (100000 * ss n)))
        nlinarith
      have := Real.exp_pos (-(1/2000) * t ^ 2)
      linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

lemma Kk_int : Tendsto (fun n => ∫ t, Kk n t) atTop (𝓝 ((Real.sqrt (2 * π) : ℝ) : ℂ)) := by
  have hlim : ∫ t : ℝ, Real.exp (-(1/2) * t ^ 2) = Real.sqrt (2 * π) := by
    rw [integral_gaussian]; congr 1; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(1/2000) * t ^ 2) + (1 + t ^ 2)⁻¹) ?_ ?_ ?_
    (Eventually.of_forall Kk_lim)
  · refine Eventually.of_forall fun n => ?_
    unfold Kk
    exact (Ψ_cont n).aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Kk_bound.mono fun n h => Eventually.of_forall h
  · exact (integrable_exp_neg_mul_sq (by norm_num)).add integrable_inv_one_add_sq

/-! ### the Euler product and eta -/

noncomputable def Pf (N : ℕ) (s : ℝ) : ℝ := ∏ i ∈ range N, (1 - Real.exp (-(s * (i + 1))))
noncomputable def Lf (s : ℝ) : ℝ := ‖∏' n : ℕ, (1 - (Complex.exp (-(s:ℂ))) ^ (n + 1))‖

lemma term_mem (s : ℝ) (hs : 0 < s) (i : ℕ) : 0 < 1 - Real.exp (-(s * (i + 1))) ∧ 1 - Real.exp (-(s * (i + 1))) ≤ 1 := by
  have : Real.exp (-(s * (i + 1))) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < s * ((i:ℝ) + 1) := by positivity
    linarith
  exact ⟨by linarith, by linarith [Real.exp_pos (-(s * (i + 1)))]⟩

lemma Pf_pos (N : ℕ) (s : ℝ) (hs : 0 < s) : 0 < Pf N s := prod_pos fun i _ => (term_mem s hs i).1

lemma Pf_tendsto (s : ℝ) (hs : 0 < s) : Tendsto (fun N => Pf N s) atTop (𝓝 (Lf s)) := by
  have hq : ‖Complex.exp (-(s:ℂ))‖ < 1 := by
    rw [Complex.norm_exp]; simp [hs]
  have h := (ModularForm.multipliable_one_sub_pow hq).hasProd.tendsto_prod_nat
  have h2 := h.norm
  refine h2.congr fun N => ?_
  unfold Pf
  have : ∏ i ∈ range N, (1 - Complex.exp (-(s:ℂ)) ^ (i + 1)) = ((∏ i ∈ range N, (1 - Real.exp (-(s * (i + 1)))) : ℝ) : ℂ) := by
    push_cast
    refine prod_congr rfl fun i _ => ?_
    rw [← Complex.exp_nat_mul]; congr 2; push_cast; ring
  rw [this, Complex.norm_real, Real.norm_of_nonneg]
  exact (Pf_pos N s hs).le

lemma weier (x : ℕ → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (S : Finset ℕ) : 1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hp : ∏ i ∈ S, (1 - x i) ≤ 1 := prod_le_one (fun i _ => sub_nonneg.2 (h1 i)) fun i _ => by linarith [h0 i]
    have hp0 : 0 ≤ ∏ i ∈ S, (1 - x i) := prod_nonneg fun i _ => sub_nonneg.2 (h1 i)
    nlinarith [h0 a, h1 a]

/-- `∑_{i ∈ [n,N)} e^{-s(i+1)} ≤ e^{-sn}/s` -/
lemma tail_sum (s : ℝ) (hs : 0 < s) (n N : ℕ) (h : n ≤ N) : s * ∑ i ∈ Ico n N, Real.exp (-(s * (i + 1))) ≤ Real.exp (-(s * n)) := by
  have hk : ∀ i ∈ Ico n N, s * Real.exp (-(s * (i + 1))) ≤ Real.exp (-(s * (i:ℝ))) - Real.exp (-(s * ((i + 1 : ℕ) : ℝ))) := by
    intro i _
    have e : Real.exp (-(s * i)) = Real.exp (-(s * (i + 1))) * Real.exp s := by rw [← Real.exp_add]; congr 1; ring
    have := Real.add_one_le_exp s
    have hp := Real.exp_pos (-(s * ((i:ℝ) + 1)))
    rw [e]; push_cast; nlinarith
  rw [mul_sum]
  refine (sum_le_sum hk).trans ?_
  have ht : ∀ M, n ≤ M → ∑ i ∈ Ico n M, (Real.exp (-(s * (i:ℝ))) - Real.exp (-(s * ((i + 1 : ℕ) : ℝ)))) = Real.exp (-(s * n)) - Real.exp (-(s * M)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih => rw [sum_Ico_succ_top hM, ih]; ring
  rw [ht N h]
  linarith [Real.exp_pos (-(s * (N:ℝ)))]

lemma Lf_bounds (s : ℝ) (hs : 0 < s) (n : ℕ) : Pf n s * (1 - Real.exp (-(s * n)) / s) ≤ Lf s ∧ Lf s ≤ Pf n s := by
  have hPn := Pf_pos n s hs
  have hsplit : ∀ N, n ≤ N → Pf N s = Pf n s * ∏ i ∈ Ico n N, (1 - Real.exp (-(s * (i + 1)))) := by
    intro N hN
    unfold Pf; rw [prod_range_mul_prod_Ico _ hN]
  constructor
  · refine ge_of_tendsto (Pf_tendsto s hs) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [hsplit N hN]
    refine mul_le_mul_of_nonneg_left ?_ hPn.le
    refine le_trans ?_ (weier (fun i => Real.exp (-(s * (i + 1)))) (fun i => (Real.exp_pos _).le) (fun i => by linarith [(term_mem s hs i).1]) (Ico n N))
    have := tail_sum s hs n N hN
    have : ∑ i ∈ Ico n N, Real.exp (-(s * (i + 1))) ≤ Real.exp (-(s * n)) / s := by rw [le_div_iff₀ hs]; linarith
    linarith
  · refine le_of_tendsto (Pf_tendsto s hs) ?_
    filter_upwards [eventually_ge_atTop n] with N hN
    rw [hsplit N hN]
    refine mul_le_of_le_one_right hPn.le (prod_le_one (fun i _ => (term_mem s hs i).1.le) fun i _ => (term_mem s hs i).2)

lemma eta_norm (s : ℝ) (z : ℂ) (hz : z = Complex.I * ((s / (2 * π) : ℝ) : ℂ)) : ‖ModularForm.eta z‖ = Real.exp (-(s / 24)) * Lf s := by
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  unfold ModularForm.eta Lf
  rw [norm_mul]
  congr 1
  · unfold Function.Periodic.qParam
    rw [Complex.norm_exp, hz]
    congr 1
    have : 2 * (π:ℂ) * Complex.I * (Complex.I * ((s / (2 * π) : ℝ) : ℂ)) / (24 : ℝ) = ((-(s / 24) : ℝ) : ℂ) := by
      push_cast
      field_simp
      rw [Complex.I_sq]; ring
    rw [show ((24:ℝ):ℂ) = (24:ℂ) by norm_num] at this
    first
      | (rw [this, Complex.ofReal_re])
      | (push_cast at this ⊢; rw [this]; norm_num)
  · congr 1
    refine tprod_congr fun n => ?_
    rw [ModularForm.eta_q_eq_cexp, hz, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    field_simp
    rw [Complex.I_sq]; ring

/-- the functional equation -/
lemma Lf_fe (s : ℝ) (hs : 0 < s) : Real.exp (-(4 * π ^ 2 / s / 24)) * Lf (4 * π ^ 2 / s) = Real.sqrt (s / (2 * π)) * (Real.exp (-(s / 24)) * Lf s) := by
  have hp := Real.pi_pos
  have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  set z : ℂ := Complex.I * ((s / (2 * π) : ℝ) : ℂ) with hz
  have hr : 0 < s / (2 * π) := by positivity
  have him : z ∈ UpperHalfPlane.upperHalfPlaneSet := by
    show 0 < z.im
    have : z.im = s / (2 * π) := by rw [hz, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [this]; exact hr
  have h := ModularForm.eta_comp_eq_csqrt_I_inv him
  have hn := congrArg norm h
  have e1 : (ModularForm.eta ∘ (fun x => -1 / x)) z = ModularForm.eta (Complex.I * (((4 * π ^ 2 / s) / (2 * π) : ℝ) : ℂ)) := by
    show ModularForm.eta (-1 / z) = _
    congr 1
    rw [hz]; push_cast
    field_simp
    rw [Complex.I_sq]; ring
  rw [e1, eta_norm (4 * π ^ 2 / s) _ rfl] at hn
  rw [hn]
  have hI : ‖Complex.sqrt Complex.I‖ = 1 := by
    rw [_root_.sqrt_eq_exp Complex.I_ne_zero, Complex.norm_exp]
    rw [Complex.log_I]; simp
  have hzn : ‖z‖ = s / (2 * π) := by
    rw [hz, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hz0 : z ≠ 0 := by rw [← norm_pos_iff, hzn]; exact hr
  have hsq : ‖Complex.sqrt z‖ = Real.sqrt (s / (2 * π)) := by
    rw [_root_.sqrt_eq_exp hz0, Complex.norm_exp, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr, ← hzn]
    congr 1
    simp [Complex.log_re]
    try ring
  show ‖(Complex.sqrt Complex.I)⁻¹ • (Complex.sqrt z * ModularForm.eta z)‖ = _
  rw [norm_smul, norm_inv, hI, inv_one, one_mul, norm_mul, hsq, eta_norm s z hz]

lemma Lf_one : Tendsto Lf atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ => 1 - Real.exp (-(s * (0:ℕ))) / s) atTop (𝓝 (1 - 0)) := by
    have : Tendsto (fun s : ℝ => 1 / s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine (this.congr fun s => ?_).const_sub 1
    simp
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have := (Lf_bounds s hs 0).1
    simpa [Pf] using this
  · filter_upwards [eventually_gt_atTop 0] with s hs
    have := (Lf_bounds s hs 0).2
    simpa [Pf] using this

lemma Lf_pos (s : ℝ) (hs : 0 < s) : 0 < Lf s := by
  -- choose n large
  have hlim : Tendsto (fun n : ℕ => Real.exp (-(s * n)) / s) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => s * (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hs
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).div_const s
    rwa [zero_div] at this
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds one_pos)).exists
  have := (Lf_bounds s hs n).1
  have := Pf_pos n s hs
  have : 0 < Pf n s * (1 - Real.exp (-(s * n)) / s) := mul_pos this (by linarith)
  linarith

/-- asymptotics of the partition-type normalisation -/
lemma Z_lim : Tendsto (fun n : ℕ => (Pf n (ss n))⁻¹ * Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n)) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have h2 : Tendsto ss atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨s_tendsto, good_ev.mono fun n hn => s_pos hn⟩
  have hinv : Tendsto (fun n => 4 * π ^ 2 / ss n) atTop atTop := by
    have := (tendsto_inv_nhdsGT_zero.comp h2).const_mul_atTop (show 0 < 4 * π ^ 2 by positivity)
    exact this.congr fun n => by simp [div_eq_mul_inv]
  have l1 := Lf_one.comp hinv
  have l2 : Tendsto (fun n => Real.exp (-(ss n / 24))) atTop (𝓝 1) := by
    have := (s_tendsto.div_const 24).neg.rexp
    simpa using this
  have l3 : Tendsto (fun n => Lf (ss n) / Pf n (ss n)) atTop (𝓝 1) := by
    have hlow : Tendsto (fun n : ℕ => 1 - Real.exp (-(ss n * n)) / ss n) atTop (𝓝 1) := by
      have : Tendsto (fun n : ℕ => Real.exp (-(ss n * n)) / ss n) atTop (𝓝 0) := by
        have hb := s_tendsto.const_mul 15
        rw [mul_zero] at hb
        refine squeeze_zero' ?_ ?_ hb
        · filter_upwards [good_ev] with n hn
          exact div_nonneg (Real.exp_pos _).le (s_pos hn).le
        · filter_upwards [good_ev] with n hn
          have hs := s_pos hn
          have hU := U_pos hn
          have hE := U_exp hn
          have hin := inv_n_le hn
          have h15 : (15:ℝ) / n = 15 * (1 / n) := by ring
          rw [div_le_iff₀ hs]
          have : Real.exp (-(ss n * n)) ≤ Uu n ^ 2 * Real.exp (-Uu n) := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (by linarith))
          nlinarith
      have := this.const_sub 1
      rwa [sub_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [good_ev] with n hn
      have hs := s_pos hn
      rw [le_div_iff₀ (Pf_pos n _ hs)]
      have := (Lf_bounds (ss n) hs n).1
      linarith
    · filter_upwards [good_ev] with n hn
      have hs := s_pos hn
      rw [div_le_one (Pf_pos n _ hs)]
      exact (Lf_bounds (ss n) hs n).2
  have h := (l2.mul (l1.inv₀ one_ne_zero)).mul l3
  norm_num at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have hs := s_pos hn
  have hP := Pf_pos n _ hs
  have hL := Lf_pos _ hs
  have hL' := Lf_pos (4 * π ^ 2 / ss n) (by positivity)
  have hfe := Lf_fe (ss n) hs
  have hsn : 4 * π ^ 2 / ss n / 24 = ss n * n := by
    have := s_sq_n hn
    rw [div_div, div_eq_iff (by positivity)]
    unfold κ at this; nlinarith
  rw [hsn] at hfe
  have hsq : Real.sqrt (2 * π / ss n) * Real.sqrt (ss n / (2 * π)) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 2 * π / ss n * (ss n / (2 * π)) = 1 := by field_simp
    rw [this, Real.sqrt_one]
  have e : Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n) = Real.exp (-(ss n / 24)) * Lf (ss n) * (Lf (4 * π ^ 2 / ss n))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hL'.ne']
    calc Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n) * Lf (4 * π ^ 2 / ss n) =
        Real.sqrt (2 * π / ss n) * (Real.exp (-(ss n * n)) * Lf (4 * π ^ 2 / ss n)) := by ring
      _ = (Real.sqrt (2 * π / ss n) * Real.sqrt (ss n / (2 * π))) * (Real.exp (-(ss n / 24)) * Lf (ss n)) := by rw [hfe]; ring
      _ = _ := by rw [hsq, one_mul]
  rw [show (Pf n (ss n))⁻¹ * Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n) = (Pf n (ss n))⁻¹ * (Real.exp (-(ss n * n)) * Real.sqrt (2 * π / ss n)) from mul_assoc _ _ _, e]
  field_simp

/-! ### coefficients -/

/-- number of partitions -/
noncomputable def pp (n : ℕ) : ℝ := (Fintype.card (Nat.Partition n) : ℝ)

noncomputable def Yk (K : ℕ) : PowerSeries ℝ := PowerSeries.mk fun j => if K ∣ j then 1 else 0

lemma Yk_mul (K : ℕ) (hK : 0 < K) : (1 - (PowerSeries.X : PowerSeries ℝ) ^ K) * Yk K = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_one]
  unfold Yk
  simp only [PowerSeries.coeff_mk]
  rcases n.eq_zero_or_pos with h | h
  · subst h; simp; omega
  · rw [if_neg h.ne' (t := (1:ℝ))]
    by_cases hd : K ∣ n
    · have hle := Nat.le_of_dvd h hd
      rw [if_pos hd, if_pos hle, if_pos (Nat.dvd_sub hd dvd_rfl), sub_self]
    · rw [if_neg hd]
      split_ifs with h1 h2
      · exact absurd ((Nat.dvd_sub_iff_left h1 dvd_rfl).1 h2) hd
      · simp
      · simp

open scoped PowerSeries.WithPiTopology in
lemma card_coeff (n : ℕ) : pp n = PowerSeries.coeff n (∏ i ∈ range n, Yk (i + 1)) := by
  classical
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℝ (fun i => i ≤ n)
  have h2 : HasProd (fun i : ℕ => if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (∏ i ∈ range n, Yk (i + 1)) := by
    have h3 := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ℕ) (f := fun i : ℕ => if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (s := range n) (fun i hi => if_neg (by simpa using hi))
    have h3e : ∏ i ∈ range n, (if i + 1 ≤ n then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1) = ∏ i ∈ range n, Yk (i + 1) := ?_
    · rw [← h3e]; exact h3
    refine prod_congr rfl fun i hi => ?_
    rw [if_pos (by have := mem_range.1 hi; omega)]
    have hc : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) = 0 := by simp
    have h4 := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
    simp only [← pow_mul] at h4
    have h5 := Yk_mul (i + 1) (Nat.succ_pos i)
    have hne : (1 - (PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h5; exact zero_ne_one h5
    exact mul_left_cancel₀ hne (h4.trans h5.symm)
  have h6 := h.unique h2
  rw [← h6, PowerSeries.coeff_mk]
  unfold pp
  congr 1
  rw [← card_univ]
  congr 1
  symm
  unfold Nat.Partition.restricted
  rw [filter_true_of_mem]
  intro p _ i hi
  rw [← p.parts_sum]
  exact Multiset.le_sum_of_mem hi

/-- complex evaluation of absolutely convergent series -/
def Ev (A : PowerSeries ℝ) (z B : ℂ) : Prop := (Summable fun j => ‖((PowerSeries.coeff j A : ℝ) : ℂ) * z ^ j‖) ∧
  HasSum (fun j => ((PowerSeries.coeff j A : ℝ) : ℂ) * z ^ j) B

lemma Ev_mul (A A' : PowerSeries ℝ) (z B B' : ℂ) (h : Ev A z B) (h' : Ev A' z B') : Ev (A * A') z (B * B') := by
  have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm h.1 h'.1
  have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h.1 h'.1
  rw [h.2.tsum_eq, h'.2.tsum_eq] at h2
  have e : ∀ n, ((PowerSeries.coeff n (A * A') : ℝ) : ℂ) * z ^ n = ∑ kl ∈ antidiagonal n, (((PowerSeries.coeff kl.1 A : ℝ) : ℂ) * z ^ kl.1) * (((PowerSeries.coeff kl.2 A' : ℝ) : ℂ) * z ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul]
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← mem_antidiagonal.1 hx, pow_add]; ring
  constructor
  · simp only [e]; exact h1
  · simp only [e]; rw [h2]; exact h1.of_norm.hasSum

lemma Ev_one (z : ℂ) : Ev 1 z 1 := by
  have h1 : ∀ j, j ∉ ({0} : Finset ℕ) → ((PowerSeries.coeff j (1 : PowerSeries ℝ) : ℝ) : ℂ) * z ^ j = 0 := by
    intro j hj
    rw [PowerSeries.coeff_one, if_neg (by simpa using hj)]; simp
  constructor
  · exact (hasSum_sum_of_ne_finset_zero (s := ({0} : Finset ℕ)) (f := fun j => ‖((PowerSeries.coeff j (1 : PowerSeries ℝ) : ℝ) : ℂ) * z ^ j‖) (L := SummationFilter.unconditional ℕ) fun i hi => by rw [h1 i hi, norm_zero]).summable
  · have := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) h1
    simpa using this

lemma Ev_Y (K : ℕ) (hK : 0 < K) (z : ℂ) (hz : ‖z‖ < 1) : Ev (Yk K) z ((1 - z ^ K)⁻¹) := by
  have hinj : Function.Injective (fun m : ℕ => K * m) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hK h
  have hzK : ‖z ^ K‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hK.ne'
  have hoff : ∀ x, x ∉ Set.range (fun m : ℕ => K * m) → ((PowerSeries.coeff x (Yk K) : ℝ) : ℂ) * z ^ x = 0 := by
    intro x hx
    unfold Yk
    rw [PowerSeries.coeff_mk, if_neg (fun ⟨m, hm⟩ => hx ⟨m, hm.symm⟩)]; simp
  have hon : ∀ m, ((PowerSeries.coeff (K * m) (Yk K) : ℝ) : ℂ) * z ^ (K * m) = (z ^ K) ^ m := by
    intro m
    unfold Yk
    rw [PowerSeries.coeff_mk, if_pos (dvd_mul_right K m), pow_mul]; simp
  constructor
  · refine (hinj.summable_iff (fun x hx => by rw [hoff x hx, norm_zero])).1 ?_
    simp only [Function.comp_def, hon]
    simpa using summable_geometric_of_lt_one (norm_nonneg _) hzK
  · refine (hinj.hasSum_iff hoff).1 ?_
    simp only [Function.comp_def, hon]
    exact hasSum_geometric_of_norm_lt_one hzK

lemma Ev_prod (n : ℕ) (z : ℂ) (hz : ‖z‖ < 1) : Ev (∏ i ∈ range n, Yk (i + 1)) z (∏ i ∈ range n, (1 - z ^ (i + 1))⁻¹) := by
  induction n with
  | zero => simpa using Ev_one z
  | succ n ih => rw [prod_range_succ, prod_range_succ]; exact Ev_mul _ _ _ _ _ ih (Ev_Y (n+1) (Nat.succ_pos n) z hz)

lemma prod_val {n : ℕ} (hn : 1000 ≤ n) (θ : ℝ) : ∏ i ∈ range n, (1 - Complex.exp (-(ss n) + Complex.I * θ) ^ (i + 1))⁻¹ =
    (((Pf n (ss n))⁻¹ : ℝ) : ℂ) * Φ n θ := by
  have hs := s_pos hn
  unfold Pf Φ
  rw [← prod_inv_distrib, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨t1, t2⟩ := term_mem (ss n) hs i
  set q := Real.exp (-(ss n * (i + 1))) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hm : mk n i = q / (1 - q) := by
    unfold mk bm
    have : Real.exp (ss n * (i + 1)) = q⁻¹ := by rw [hq, ← Real.exp_neg, neg_neg]
    rw [this]; field_simp
  have hz : Complex.exp (-(ss n) + Complex.I * θ) ^ (i + 1) = (q : ℂ) * Complex.exp (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) := by
    rw [hq, ← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hz]
  unfold Ge
  rw [hm, Complex.ofReal_inv, ← mul_inv]
  congr 1
  have h1 : ((1 - q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast t1.ne'
  push_cast at h1 ⊢
  field_simp
  ring

lemma main_id {n : ℕ} (hn : 1000 ≤ n) : 2 * π * ((pp n : ℂ) * (Real.exp (-(ss n * n)) : ℝ)) =
    (((Pf n (ss n))⁻¹ * τ n : ℝ) : ℂ) * ∫ t, Kk n t := by
  have hτ := tau_pos hn
  have hp := Real.pi_pos
  have hs := s_pos hn
  set A := ∏ i ∈ range n, Yk (i + 1) with hA
  set ρ := Real.exp (-ss n) with hρ
  have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; linarith
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hzn : ∀ θ : ℝ, ‖Complex.exp (-(ss n) + Complex.I * θ)‖ = ρ := by
    intro θ; rw [Complex.norm_exp, hρ]; congr 1; simp
  have hsum0 : Summable fun j => |PowerSeries.coeff j A| * ρ ^ j := by
    have := (Ev_prod n (Complex.exp (-(ss n) + Complex.I * (0:ℝ))) (by rw [hzn]; exact hρ1)).1
    refine this.congr fun j => ?_
    rw [norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs]
  -- termwise integration
  have hint : HasSum (fun j : ℕ => ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(ss n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))))
      (∫ θ in (-π)..π, (∏ i ∈ range n, (1 - Complex.exp (-(ss n) + Complex.I * θ) ^ (i + 1))⁻¹) * Complex.exp (-(Complex.I * (n * θ : ℝ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => |PowerSeries.coeff j A| * ρ ^ j) ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · intro j
      refine Eventually.of_forall fun θ _ => ?_
      rw [norm_mul, norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]
    · exact Eventually.of_forall fun θ _ => hsum0
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      exact ((Ev_prod n _ (by rw [hzn]; exact hρ1)).2).mul_right _
  have hterm : ∀ j : ℕ, ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(ss n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))) =
      if j = n then 2 * π * ((pp n : ℂ) * (Real.exp (-(ss n * n)) : ℝ)) else 0 := by
    intro j
    have e : ∀ θ : ℝ, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(ss n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))) =
        (((PowerSeries.coeff j A : ℝ) : ℂ) * (Real.exp (-(ss n * j)) : ℝ)) * Complex.exp (Complex.I * (((j:ℤ) - (n:ℤ) : ℤ) : ℂ) * θ) := by
      intro θ
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, int_exp]
    by_cases h : j = n
    · subst h
      rw [if_pos rfl, if_pos (by simp), hA, card_coeff]; ring
    · rw [if_neg h, if_neg (by omega), mul_zero]
  simp only [hterm] at hint
  have h1 := hint.unique (hasSum_ite_eq n _)
  rw [← h1]
  simp only [prod_val hn, mul_assoc]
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

lemma main_re {n : ℕ} (hn : 1000 ≤ n) : 2 * π * (pp n * Real.exp (-(ss n * n))) = (Pf n (ss n))⁻¹ * τ n * (∫ t, Kk n t).re := by
  have h := congrArg Complex.re (main_id hn)
  rw [Complex.re_ofReal_mul] at h
  rw [← h]
  have : (2 * (π:ℂ) * ((pp n : ℂ) * (Real.exp (-(ss n * n)) : ℝ))) = ((2 * π * (pp n * Real.exp (-(ss n * n))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-- the Hardy-Ramanujan main term -/
noncomputable def HR (n : ℕ) : ℝ := Real.exp (π * Real.sqrt (2 * n / 3)) / (4 * Real.sqrt 3 * n)

theorem hardy_ramanujan : Tendsto (fun n : ℕ => pp n / HR n) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have hI : Tendsto (fun n => (∫ t, Kk n t).re) atTop (𝓝 (Real.sqrt (2 * π))) := by
    have := (Complex.continuous_re.tendsto _).comp Kk_int
    rwa [Complex.ofReal_re] at this
  have hs0 : Real.sqrt (2 * π) ≠ 0 := by positivity
  have h := Z_lim.mul (hI.div_const (Real.sqrt (2 * π)))
  rw [div_self hs0, one_mul] at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have h0 : (0:ℝ) < n := by have := n_pos hn; linarith
  have hs := s_pos hn
  have hτ := tau_pos hn
  have hm := main_re hn
  have hκ := κ_pos
  have e2 : π * Real.sqrt (2 * n / 3) = 2 * (ss n * n) := by
    have hsq : (π * Real.sqrt (2 * n / 3)) ^ 2 = (2 * (ss n * n)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, s_sq hn]; unfold κ; field_simp; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  set II := (∫ t, Kk n t).re with hII
  set Z := (Pf n (ss n))⁻¹ with hZ
  have ha : pp n = Z * τ n * II * Real.exp (ss n * n) / (2 * π) := by
    rw [eq_div_iff (by positivity), ← hm, Real.exp_neg]
    have := Real.exp_pos (ss n * n)
    field_simp
  -- constants: τ * 4√3 n /(2π) = sqrt(2π/s)/sqrt(2π)
  have hc : τ n * (4 * Real.sqrt 3 * n) / (2 * π) = Real.sqrt (2 * π / ss n) / Real.sqrt (2 * π) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, tau_sq hn, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h5 := s_sq_n hn
    have h6 : ss n ^ 3 * ((4:ℝ) ^ 2 * 3 * n ^ 2) = 48 * (ss n ^ 2 * n) ^ 2 / ss n := by field_simp; ring
    have h7 : ss n ^ 3 / (4 * κ) * ((4:ℝ) ^ 2 * 3 * n ^ 2) / (2 * π) ^ 2 = (ss n ^ 3 * ((4:ℝ) ^ 2 * 3 * n ^ 2)) / (4 * κ) / (2 * π) ^ 2 := by ring
    rw [h7, h6, h5]
    unfold κ
    field_simp
    norm_num
  unfold HR
  rw [ha, e2]
  have hexp : Real.exp (2 * (ss n * n)) = Real.exp (ss n * n) * Real.exp (ss n * n) := by rw [← Real.exp_add]; congr 1; ring
  rw [hexp, Real.exp_neg]
  have hE := Real.exp_pos (ss n * n)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hl : Z * τ n * II * Real.exp (ss n * n) / (2 * π) / (Real.exp (ss n * n) * Real.exp (ss n * n) / (4 * Real.sqrt 3 * n)) =
      Z * (Real.exp (ss n * n))⁻¹ * II * (τ n * (4 * Real.sqrt 3 * n) / (2 * π)) := by
    field_simp
  rw [hl, hc]
  field_simp

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### partitions with a given part -/

open scoped Classical in
/-- total multiplicity of `m` over all partitions of `n` -/
noncomputable def cm (n m : ℕ) : ℕ := ∑ P : Nat.Partition n, P.parts.count m

def addPart (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (Q : Nat.Partition (n - m)) : Nat.Partition n where
  parts := m ::ₘ Q.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.1 hi with h | h
    · rw [h]; exact hm
    · exact Q.parts_pos h
  parts_sum := by rw [Multiset.sum_cons, Q.parts_sum]; omega

lemma addPart_inj (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) : Function.Injective (addPart n m hm hmn) := by
  intro Q Q' h
  have := congrArg Nat.Partition.parts h
  unfold addPart at this
  exact Nat.Partition.ext ((Multiset.cons_inj_right m).1 this)

open scoped Classical in
lemma sum_mem (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) (f : Nat.Partition n → ℕ) :
    ∑ P ∈ univ.filter (fun P : Nat.Partition n => m ∈ P.parts), f P = ∑ Q : Nat.Partition (n - m), f (addPart n m hm hmn Q) := by
  symm
  refine sum_bij (fun Q _ => addPart n m hm hmn Q) ?_ ?_ ?_ ?_
  · intro Q _
    exact mem_filter.2 ⟨mem_univ _, Multiset.mem_cons_self m Q.parts⟩
  · intro Q _ Q' _ h; exact addPart_inj n m hm hmn h
  · intro P hP
    have hmem := (mem_filter.1 hP).2
    refine ⟨⟨P.parts.erase m, fun {i} hi => P.parts_pos (Multiset.mem_of_mem_erase hi), ?_⟩, mem_univ _, ?_⟩
    · have h := P.parts_sum
      rw [← Multiset.cons_erase hmem, Multiset.sum_cons] at h
      omega
    · exact Nat.Partition.ext (Multiset.cons_erase hmem)
  · intro Q _; rfl

lemma pp_nonneg (n : ℕ) : 0 ≤ pp n := Nat.cast_nonneg _

open scoped Classical in
lemma cm_rec (n m : ℕ) (hm : 0 < m) (hmn : m ≤ n) : (cm n m : ℝ) = cm (n - m) m + pp (n - m) := by
  have h1 : cm n m = ∑ P ∈ univ.filter (fun P : Nat.Partition n => m ∈ P.parts), P.parts.count m := by
    unfold cm
    rw [sum_filter]
    refine sum_congr rfl fun P _ => ?_
    split_ifs with h
    · rfl
    · exact Multiset.count_eq_zero_of_notMem h
  rw [h1, sum_mem n m hm hmn]
  have h2 : ∀ Q : Nat.Partition (n - m), (addPart n m hm hmn Q).parts.count m = Q.parts.count m + 1 := by
    intro Q
    show (m ::ₘ Q.parts).count m = _
    rw [Multiset.count_cons_self]
  simp only [h2]
  rw [sum_add_distrib]
  unfold cm pp
  simp

open scoped Classical in
lemma cm_zero (n m : ℕ) (h : n < m) : cm n m = 0 := by
  unfold cm
  refine sum_eq_zero fun P _ => Multiset.count_eq_zero_of_notMem fun hmem => ?_
  have : m ≤ n := by rw [← P.parts_sum]; exact Multiset.le_sum_of_mem hmem
  omega

lemma pp_mono : Monotone pp := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold pp
  have h := Fintype.card_le_of_injective _ (addPart_inj (n+1) 1 one_pos (by omega))
  simp only [Nat.add_sub_cancel] at h
  exact_mod_cast h

noncomputable def Tp (n : ℕ) : ℝ := ∑ i ∈ range n, pp i

lemma Tp_split (n m : ℕ) (h : m ≤ n) : Tp (n - m) + m * pp (n - m) ≤ Tp n ∧ Tp n ≤ Tp (n - m) + m * pp n := by
  have e : Tp n = Tp (n - m) + ∑ i ∈ Ico (n - m) n, pp i := by
    unfold Tp; rw [sum_range_add_sum_Ico _ (Nat.sub_le n m)]
  have hc : (Ico (n - m) n).card = m := by rw [Nat.card_Ico]; omega
  rw [e]
  constructor
  · have : ∑ i ∈ Ico (n - m) n, pp (n - m) ≤ ∑ i ∈ Ico (n - m) n, pp i := sum_le_sum fun i hi => pp_mono (mem_Ico.1 hi).1
    rw [sum_const, hc, nsmul_eq_mul] at this
    linarith
  · have : ∑ i ∈ Ico (n - m) n, pp i ≤ ∑ i ∈ Ico (n - m) n, pp n := sum_le_sum fun i hi => pp_mono (mem_Ico.1 hi).2.le
    rw [sum_const, hc, nsmul_eq_mul] at this
    linarith

lemma cm_bounds (m : ℕ) (hm : 0 < m) : ∀ n, (m:ℝ) * cm n m ≤ Tp n ∧ Tp n ≤ m * cm n m + m * pp n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : m ≤ n
    · obtain ⟨i1, i2⟩ := ih (n - m) (by omega)
      obtain ⟨t1, t2⟩ := Tp_split n m h
      rw [cm_rec n m hm h]
      have hmono : pp (n - m) ≤ pp n := pp_mono (Nat.sub_le n m)
      have hm0 : (0:ℝ) ≤ m := by positivity
      constructor
      · nlinarith
      · nlinarith
    · rw [cm_zero n m (by omega)]
      have hT0 : 0 ≤ Tp n := sum_nonneg fun i _ => pp_nonneg i
      refine ⟨by simpa using hT0, ?_⟩
      have : Tp n ≤ ∑ i ∈ range n, pp n := sum_le_sum fun i hi => pp_mono (mem_range.1 hi).le
      rw [sum_const, card_range, nsmul_eq_mul] at this
      have h2 : (n:ℝ) ≤ m := by exact_mod_cast (by omega : n ≤ m)
      have := mul_le_mul_of_nonneg_right h2 (pp_nonneg n)
      push_cast
      linarith

/-! ### summation -/

/-- the target -/
noncomputable def FF (n : ℕ) : ℝ := Real.exp (Real.sqrt (2 * (n : ℝ) / 3) * Real.pi) / (2 * Real.pi * Real.sqrt (2 * (n : ℝ)))

noncomputable def cc : ℝ := π * Real.sqrt (2 / 3)
lemma cc_pos : 0 < cc := by unfold cc; have := Real.pi_pos; positivity

lemma expo (n : ℕ) : Real.sqrt (2 * (n : ℝ) / 3) * Real.pi = cc * Real.sqrt n := by
  unfold cc
  rw [show 2 * (n:ℝ) / 3 = 2 / 3 * n by ring, Real.sqrt_mul (by norm_num)]; ring

lemma FF_eq (n : ℕ) : FF n = Real.exp (cc * Real.sqrt n) / (2 * π * Real.sqrt 2 * Real.sqrt n) := by
  unfold FF
  rw [expo, Real.sqrt_mul (by norm_num)]; ring_nf

lemma HR_eq (n : ℕ) : HR n = Real.exp (cc * Real.sqrt n) / (4 * Real.sqrt 3 * n) := by
  unfold HR
  rw [← expo, mul_comm π]

/-- `FF n / HR n = √(6n)/π` -/
lemma FF_HR (n : ℕ) (hn : 0 < n) : FF n = HR n * (Real.sqrt (6 * n) / π) := by
  have hp := Real.pi_pos
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [FF_eq, HR_eq, show 6 * (n:ℝ) = 2 * 3 * n by ring, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hn2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hs : Real.sqrt (n:ℝ) ≠ 0 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hE := Real.exp_pos (cc * Real.sqrt n)
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  calc Real.exp (cc * Real.sqrt n) * (4 * Real.sqrt 3 * n * π) = Real.exp (cc * Real.sqrt n) * Real.sqrt 3 * π * (2 * 2 * n) := by ring
    _ = Real.exp (cc * Real.sqrt n) * Real.sqrt 3 * π * (2 * (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt n * Real.sqrt n)) := by rw [h2, hn2]
    _ = _ := by ring

lemma inv_sqrt : Tendsto (fun n : ℕ => 1 / Real.sqrt n) atTop (𝓝 0) := by
  have h := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop h

/-- `(FF(n+1) - FF n)/HR n → 1` -/
lemma FF_step : Tendsto (fun n : ℕ => (FF (n+1) - FF n) / HR n) atTop (𝓝 1) := by
  have hp := Real.pi_pos
  have hc := cc_pos
  -- d n = c(√(n+1) - √n)
  set d : ℕ → ℝ := fun n => cc * (Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) with hd
  have hd1 : Tendsto (fun n : ℕ => d n * Real.sqrt n) atTop (𝓝 (cc / 2)) := by
    have hr : Tendsto (fun n : ℕ => Real.sqrt (((n+1 : ℕ):ℝ) / n)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1:ℝ) + 1 / n) atTop (𝓝 (1 + 0)) := tendsto_one_div_atTop_nhds_zero_nat.const_add 1
      rw [add_zero] at h1
      have := (Real.continuous_sqrt.tendsto 1).comp h1
      rw [Real.sqrt_one] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn0 : (0:ℝ) < n := by exact_mod_cast hn
      simp only [Function.comp]
      congr 1; push_cast; field_simp
    have h2 : Tendsto (fun n : ℕ => cc / (Real.sqrt (((n+1 : ℕ):ℝ) / n) + 1)) atTop (𝓝 (cc / 2)) := by
      have := (tendsto_const_nhds (x := cc)).div (hr.add_const 1) (by norm_num)
      rw [show (1:ℝ) + 1 = 2 by norm_num] at this
      exact this
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
    have hs1 : 0 < Real.sqrt ((n+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have q1 : Real.sqrt (n:ℝ) * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
    have q2 : Real.sqrt ((n+1 : ℕ):ℝ) * Real.sqrt ((n+1 : ℕ):ℝ) = ((n+1 : ℕ):ℝ) := Real.mul_self_sqrt (by positivity)
    have hdiff : (Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) * (Real.sqrt ((n+1 : ℕ):ℝ) + Real.sqrt n) = 1 := by
      push_cast at q2 ⊢; nlinarith
    rw [Real.sqrt_div (by positivity)]
    simp only [hd]
    rw [div_eq_iff (by positivity)]
    have : cc * (Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) * Real.sqrt n * (Real.sqrt ((n+1 : ℕ):ℝ) / Real.sqrt n + 1) =
        cc * ((Real.sqrt ((n+1 : ℕ):ℝ) - Real.sqrt n) * (Real.sqrt ((n+1 : ℕ):ℝ) + Real.sqrt n)) := by field_simp
    rw [this, hdiff, mul_one]
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have := hd1.mul inv_sqrt
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hs : Real.sqrt (n:ℝ) ≠ 0 := by positivity
    field_simp
  -- (e^d - 1) √n → c/2
  have he : Tendsto (fun n : ℕ => (Real.exp (d n) - 1) * Real.sqrt n) atTop (𝓝 (cc / 2)) := by
    have hslope : Tendsto (fun n : ℕ => dslope Real.exp 0 (d n)) atTop (𝓝 1) := by
      have hcont : Continuous (dslope Real.exp 0) := by
        rw [← continuousOn_univ]
        exact (continuousOn_dslope (by simp)).2 ⟨Real.continuous_exp.continuousOn, Real.differentiable_exp.differentiableAt⟩
      have := (hcont.tendsto 0).comp hd0
      rw [dslope_same, Real.deriv_exp, Real.exp_zero] at this
      exact this
    have := hslope.mul hd1
    rw [one_mul] at this
    refine this.congr fun n => ?_
    have hs : dslope Real.exp 0 (d n) * d n = Real.exp (d n) - 1 := by
      have := sub_smul_dslope Real.exp 0 (d n)
      rw [sub_zero, smul_eq_mul, Real.exp_zero] at this
      linarith
    rw [← hs]; ring
  -- sqrt ratio
  have hrat : Tendsto (fun n : ℕ => Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ)) atTop (𝓝 1) := by
    have := (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1:ℝ))
    rw [Real.sqrt_one] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [Real.sqrt_div (by positivity)]; push_cast; rfl
  have hrat2 : Tendsto (fun n : ℕ => (Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ) - 1) * Real.sqrt n) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => -(d n / cc) * (Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ))) atTop (𝓝 (-(0 / cc) * 1)) := ((hd0.div_const cc).neg).mul hrat
    norm_num at h1
    refine h1.congr fun n => ?_
    have hs1 : Real.sqrt ((n+1 : ℕ):ℝ) ≠ 0 := by positivity
    simp only [hd]
    push_cast at hs1 ⊢
    field_simp
    ring
  have hfin := ((he.mul hrat).add hrat2).mul_const (Real.sqrt 6 / π)
  have hval : (cc / 2 * 1 + 0) * (Real.sqrt 6 / π) = 1 := by
    unfold cc
    have : Real.sqrt (2/3) * Real.sqrt 6 = 2 := by
      rw [← Real.sqrt_mul (by norm_num), show (2:ℝ)/3 * 6 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hp0 : π ≠ 0 := hp.ne'
    have h9 : π * Real.sqrt (2/3) * Real.sqrt 6 = π * 2 := by rw [mul_assoc, this]
    rw [mul_one, add_zero, div_mul_div_comm, h9]
    field_simp
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  have hs1 : 0 < Real.sqrt ((n+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
  have hHR : 0 < HR n := by rw [HR_eq]; positivity
  have hF := FF_HR n hn
  have hF1 : FF (n+1) = FF n * (Real.exp (d n) * (Real.sqrt n / Real.sqrt ((n+1 : ℕ):ℝ))) := by
    rw [FF_eq, FF_eq]
    have : Real.exp (cc * Real.sqrt ((n+1 : ℕ):ℝ)) = Real.exp (cc * Real.sqrt n) * Real.exp (d n) := by
      rw [← Real.exp_add]; congr 1; simp only [hd]; ring
    rw [this]
    field_simp
  rw [hF1, hF, show 6 * (n:ℝ) = 6 * n by rfl, Real.sqrt_mul (by norm_num)]
  field_simp
  ring

lemma FF_top : Tendsto FF atTop atTop := by
  have hp := Real.pi_pos
  have hc := cc_pos
  have h1 : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => cc ^ 2 / 2 / (2 * π * Real.sqrt 2) * Real.sqrt n) atTop atTop := h1.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  rw [FF_eq]
  have := Real.pow_div_factorial_le_exp (cc * Real.sqrt n) (by positivity) 2
  norm_num [Nat.factorial] at this
  calc cc ^ 2 / 2 / (2 * π * Real.sqrt 2) * Real.sqrt n = ((cc * Real.sqrt n) ^ 2 / 2) / (2 * π * Real.sqrt 2 * Real.sqrt n) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right this (by positivity)

lemma pp_pos (n : ℕ) : 0 < pp n := by
  unfold pp
  have : 0 < Fintype.card (Nat.Partition n) := Fintype.card_pos
  exact_mod_cast this

lemma Tp_top : Tendsto Tp atTop atTop := by
  have : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) this
  have h0 : ∀ i, 1 ≤ pp i := fun i => by
    have : 0 < Fintype.card (Nat.Partition i) := Fintype.card_pos
    unfold pp; exact_mod_cast this
  calc (n:ℝ) = ∑ i ∈ range n, (1:ℝ) := by simp
    _ ≤ Tp n := sum_le_sum fun i _ => h0 i

lemma Tp_FF : Tendsto (fun n => FF n / Tp n) atTop (𝓝 1) := by
  -- ΔFF - p = o(p)
  have h1 : Tendsto (fun n : ℕ => (FF (n+1) - FF n) / pp n) atTop (𝓝 1) := by
    have := FF_step.div hardy_ramanujan one_ne_zero
    rw [div_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hHR : HR n ≠ 0 := by rw [HR_eq]; have hn0 : (0:ℝ) < n := by exact_mod_cast hn
                              positivity
    have := (pp_pos n).ne'
    simp only [Pi.div_apply]
    field_simp
  have h2 : (fun n : ℕ => (FF (n+1) - FF n) - pp n) =o[atTop] pp := by
    rw [Asymptotics.isLittleO_iff_tendsto (fun n h => absurd h (pp_pos n).ne')]
    have := h1.sub_const 1
    rw [sub_self] at this
    refine this.congr fun n => ?_
    rw [sub_div (FF (n+1) - FF n), div_self (pp_pos n).ne']
  have h3 := h2.sum_range (fun n => pp_nonneg n) Tp_top
  have e : ∀ n, ∑ i ∈ range n, ((FF (i+1) - FF i) - pp i) = FF n - FF 0 - Tp n := by
    intro n; rw [sum_sub_distrib, sum_range_sub]; rfl
  simp only [e] at h3
  have hT : ∀ᶠ n in atTop, Tp n ≠ 0 := (Tp_top.eventually_gt_atTop 0).mono fun n h => h.ne'
  have h4 := h3.tendsto_div_nhds_zero
  have h5 : Tendsto (fun n => FF 0 / Tp n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Tp_top
  have h6 := (h4.add h5).add_const 1
  rw [zero_add, zero_add] at h6
  refine h6.congr' ?_
  filter_upwards [hT] with n hn
  have hs : ∑ i ∈ range n, pp i = Tp n := rfl
  rw [hs]
  field_simp
  ring

lemma pp_FF : Tendsto (fun n : ℕ => pp n * Real.sqrt (6 * n) / π / FF n) atTop (𝓝 1) := by
  refine hardy_ramanujan.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have hHR : HR n ≠ 0 := by rw [HR_eq]; positivity
  have hs : Real.sqrt (6 * (n:ℝ)) ≠ 0 := by positivity
  rw [FF_HR n hn]
  field_simp

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### adding a fixed multiset of parts -/

def addM (n r : ℕ) (R : Multiset ℕ) (hR : ∀ i ∈ R, 0 < i) (hr : R.sum = r) (hs : r ≤ n) (Q : Nat.Partition (n - r)) : Nat.Partition n where
  parts := R + Q.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.1 hi with h | h
    · exact hR i h
    · exact Q.parts_pos h
  parts_sum := by rw [Multiset.sum_add, Q.parts_sum]; omega

lemma msum_le (R S : Multiset ℕ) (h : R ≤ S) : R.sum ≤ S.sum := by
  obtain ⟨T, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [Multiset.sum_add]; omega

/-- partitions of `n` containing `R` and satisfying `pr` correspond to partitions of the rest -/
lemma card_addM (n r : ℕ) (R : Multiset ℕ) (hR : ∀ i ∈ R, 0 < i) (hr : R.sum = r) (hs : r ≤ n) (pr : Nat.Partition n → Prop)
    [DecidablePred fun P : Nat.Partition n => R ≤ P.parts ∧ pr P] [DecidablePred fun Q : Nat.Partition (n - r) => pr (addM n r R hR hr hs Q)] :
    (univ.filter fun P : Nat.Partition n => R ≤ P.parts ∧ pr P).card = (univ.filter fun Q : Nat.Partition (n - r) => pr (addM n r R hR hr hs Q)).card := by
  symm
  refine card_bij (fun Q _ => addM n r R hR hr hs Q) ?_ ?_ ?_
  · intro Q hQ
    exact mem_filter.2 ⟨mem_univ _, Multiset.le_add_right R Q.parts, (mem_filter.1 hQ).2⟩
  · intro Q _ Q' _ h
    have := congrArg Nat.Partition.parts h
    exact Nat.Partition.ext (add_left_cancel (this : R + Q.parts = R + Q'.parts))
  · intro P hP
    obtain ⟨h1, h2⟩ := (mem_filter.1 hP).2
    obtain ⟨T, hT⟩ := Multiset.le_iff_exists_add.1 h1
    have hsum : T.sum = n - r := by
      have := P.parts_sum
      rw [hT, Multiset.sum_add] at this; omega
    have he : addM n r R hR hr hs ⟨T, fun {i} hi => P.parts_pos (by rw [hT]; exact Multiset.mem_add.2 (Or.inr hi)), hsum⟩ = P := Nat.Partition.ext hT.symm
    refine ⟨⟨T, fun {i} hi => P.parts_pos (by rw [hT]; exact Multiset.mem_add.2 (Or.inr hi)), hsum⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, he⟩
    rw [he]; exact h2

lemma part_le (n : ℕ) (P : Nat.Partition n) (j : ℕ) (h : j ∈ P.parts) : j ≤ n := by
  rw [← P.parts_sum]; exact Multiset.le_sum_of_mem h

/-! ### partitions without ones -/

open scoped Classical in
noncomputable def ff (n : ℕ) : ℕ := (univ.filter fun P : Nat.Partition n => 1 ∉ P.parts).card

open scoped Classical in
lemma ff_rec (n : ℕ) (hn : 1 ≤ n) : (ff n : ℝ) = pp n - pp (n - 1) := by
  have h1 := card_addM n 1 {1} (by simp) (by simp) hn (fun _ => True)
  have h2 : (univ.filter fun P : Nat.Partition n => ({1} : Multiset ℕ) ≤ P.parts ∧ True) = univ.filter fun P : Nat.Partition n => ¬ (1 ∉ P.parts) := by
    ext P; simp
  rw [h2] at h1
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Nat.Partition n))) (fun P => 1 ∉ P.parts)
  rw [h1] at h3
  unfold ff pp
  have h4 : (univ.filter fun Q : Nat.Partition (n - 1) => True).card = Fintype.card (Nat.Partition (n-1)) := by simp
  rw [h4, card_univ] at h3
  rw [← h3]; push_cast; ring

lemma pp_zero : pp 0 = 1 := by unfold pp; simp

open scoped Classical in
lemma ff_zero : ff 0 = 1 := by
  unfold ff
  rw [filter_true_of_mem]
  · simp
  · intro P _ h
    have := part_le 0 P 1 h
    omega

lemma exists_max (n : ℕ) (hn : 1 ≤ n) (P : Nat.Partition n) : ∃ M ∈ P.parts, ∀ x ∈ P.parts, x ≤ M := by
  have hne : P.parts.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h
    have := P.parts_sum
    rw [h, Multiset.sum_zero] at this; omega
  refine ⟨P.parts.toFinset.max' hne, Multiset.mem_toFinset.1 (max'_mem _ hne), fun x hx => le_max' _ _ (Multiset.mem_toFinset.2 hx)⟩

open scoped Classical in
lemma ff_mono1 (n : ℕ) (hn : 1 ≤ n) : ff n ≤ ff (n + 1) := by
  choose M hM1 hM2 using exists_max n hn
  set up : Nat.Partition n → Nat.Partition (n + 1) := fun P =>
    ⟨(M P + 1) ::ₘ P.parts.erase (M P), by
      intro i hi
      rcases Multiset.mem_cons.1 hi with h | h
      · omega
      · exact P.parts_pos (Multiset.mem_of_mem_erase h), by
      have h := P.parts_sum
      rw [← Multiset.cons_erase (hM1 P), Multiset.sum_cons] at h
      rw [Multiset.sum_cons]; omega⟩ with hup
  have hpu : ∀ P, (up P).parts = (M P + 1) ::ₘ P.parts.erase (M P) := fun P => rfl
  unfold ff
  refine card_le_card_of_injOn up ?_ ?_
  · intro P hP
    have h1 := (mem_filter.1 (mem_coe.1 hP)).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    rw [hpu, Multiset.mem_cons]
    rintro (h | h)
    · have := P.parts_pos (hM1 P); omega
    · exact h1 (Multiset.mem_of_mem_erase h)
  · intro P _ Q _ h
    have hp := congrArg Nat.Partition.parts h
    rw [hpu, hpu] at hp
    have hle : ∀ P Q : Nat.Partition n, (M P + 1) ::ₘ P.parts.erase (M P) = (M Q + 1) ::ₘ Q.parts.erase (M Q) → M P ≤ M Q := by
      intro P Q h
      have : M P + 1 ∈ (M Q + 1) ::ₘ Q.parts.erase (M Q) := by rw [← h]; exact Multiset.mem_cons_self _ _
      rcases Multiset.mem_cons.1 this with h1 | h1
      · omega
      · have := hM2 Q _ (Multiset.mem_of_mem_erase h1); omega
    have hMe : M P = M Q := le_antisymm (hle P Q hp) (hle Q P hp.symm)
    rw [hMe] at hp
    have h2 := (Multiset.cons_inj_right _).1 hp
    refine Nat.Partition.ext ?_
    rw [← Multiset.cons_erase (hM1 P), ← Multiset.cons_erase (hM1 Q), hMe, h2]

/-- `F' = f` except `F'(0) = 0`; it is monotone -/
noncomputable def Fp (n : ℕ) : ℝ := if n = 0 then 0 else ff n

lemma Fp_mono : Monotone Fp := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold Fp
  by_cases h : n = 0
  · subst h; simp
  · rw [if_neg h, if_neg (Nat.succ_ne_zero n)]
    exact_mod_cast ff_mono1 n (by omega)

lemma Fp_nonneg (n : ℕ) : 0 ≤ Fp n := by unfold Fp; split_ifs <;> positivity
lemma ff_le (n : ℕ) : (ff n : ℝ) ≤ Fp n + 1 := by
  unfold Fp
  by_cases h : n = 0
  · subst h; rw [ff_zero]; simp
  · rw [if_neg h]; linarith

lemma Fp_sum (n : ℕ) (hn : 1 ≤ n) : ∑ i ∈ range n, Fp i ≤ pp n := by
  have h : ∀ m, ∑ i ∈ range (m+1), Fp i = pp m - 1 := by
    intro m
    induction m with
    | zero => simp [Fp, pp_zero]
    | succ m ih =>
      rw [sum_range_succ, ih]
      unfold Fp
      rw [if_neg (Nat.succ_ne_zero m), ff_rec (m+1) (by omega), Nat.add_sub_cancel]; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [h]
  have := pp_mono (Nat.le_succ m)
  linarith

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### mex: combinatorics -/

lemma mv (a : ℕ) (s : Finset ℕ) : a ∈ s.val ↔ a ∈ s := Iff.rfl

open scoped Classical in
noncomputable def cS (S : Set ℕ) (N : ℕ) : ℕ := (univ.filter fun Q : Nat.Partition N => ∀ i ∈ Q.parts, i ∈ S).card

open scoped Classical in
lemma cS_rec (S : Set ℕ) (a : ℕ) (ha : 0 < a) (haS : a ∈ S) (N : ℕ) :
    cS S N = cS (S \ {a}) N + if a ≤ N then cS S (N - a) else 0 := by
  have h3 := card_filter_add_card_filter_not (s := univ.filter fun Q : Nat.Partition N => ∀ i ∈ Q.parts, i ∈ S) (fun Q => a ∉ Q.parts)
  rw [filter_filter, filter_filter] at h3
  unfold cS
  rw [← h3]
  congr 1
  · congr 1
    ext Q
    simp only [mem_filter, mem_univ, true_and, Set.mem_diff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, h'⟩ i hi
      exact ⟨h i hi, fun e => h' (e ▸ hi)⟩
    · intro h
      exact ⟨fun i hi => (h i hi).1, fun h' => (h a h').2 rfl⟩
  · split_ifs with h
    · have h5 := card_addM N a {a} (by simp; omega) (by simp) h (fun Q => ∀ i ∈ Q.parts, i ∈ S)
      have h6 : (univ.filter fun Q : Nat.Partition N => (∀ i ∈ Q.parts, i ∈ S) ∧ ¬ (a ∉ Q.parts)) = univ.filter fun Q : Nat.Partition N => ({a} : Multiset ℕ) ≤ Q.parts ∧ ∀ i ∈ Q.parts, i ∈ S := by
        ext Q; simp [and_comm]
      rw [h6, h5]
      congr 1
      ext Q
      simp only [mem_filter, mem_univ, true_and]
      show (∀ i ∈ ({a} : Multiset ℕ) + Q.parts, i ∈ S) ↔ _
      constructor
      · intro h i hi; exact h i (Multiset.mem_add.2 (Or.inr hi))
      · intro h i hi
        rcases Multiset.mem_add.1 hi with h1 | h1
        · rw [Multiset.mem_singleton.1 h1]; exact haS
        · exact h i h1
    · rw [filter_false_of_mem]
      · simp
      · rintro Q _ ⟨_, h'⟩
        rw [not_not] at h'
        exact h (part_le N Q a h')

noncomputable def GS (S : Set ℕ) : PowerSeries ℤ := PowerSeries.mk fun N => (cS S N : ℤ)

lemma GS_rec (S : Set ℕ) (a : ℕ) (ha : 0 < a) (haS : a ∈ S) : GS (S \ {a}) = (1 - PowerSeries.X ^ a) * GS S := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  unfold GS
  simp only [PowerSeries.coeff_mk]
  have := cS_rec S a ha haS N
  rw [this]
  split_ifs <;> push_cast <;> ring

/-- parts `≤ m` or `> k`, at most `y` of them `≤ m` -/
noncomputable def Um (k m y N : ℕ) : ℕ := by
  classical
  exact (univ.filter fun Q : Nat.Partition N => (∀ i ∈ Q.parts, i ≤ m ∨ k < i) ∧ Q.parts.countP (fun x => x ≤ m) ≤ y).card

lemma Um_zero (k m N : ℕ) (y : ℕ) (hmk : m ≤ k) (h : m = 0 ∨ y = 0) : Um k m y N = cS {i | k < i} N := by
  classical
  unfold Um cS
  congr 1
  ext Q
  simp only [mem_filter, mem_univ, true_and, Set.mem_setOf_eq]
  rcases h with rfl | rfl
  · constructor
    · rintro ⟨h1, _⟩ i hi
      have := Q.parts_pos hi
      rcases h1 i hi with h | h <;> omega
    · intro h1
      refine ⟨fun i hi => Or.inr (h1 i hi), ?_⟩
      rw [Multiset.countP_eq_zero.2]
      · omega
      · intro i hi
        have := Q.parts_pos hi; omega
  · constructor
    · rintro ⟨h1, h3⟩ i hi
      rcases h1 i hi with h | h
      · exact absurd h (Multiset.countP_eq_zero.1 (Nat.le_zero.1 h3) i hi)
      · exact h
    · intro h1
      refine ⟨fun i hi => Or.inr (h1 i hi), ?_⟩
      rw [Multiset.countP_eq_zero.2]
      intro i hi
      have := h1 i hi; omega

lemma Um_rec (k m y N : ℕ) (hm : m + 1 < k) : Um k (m+1) (y+1) N = Um k m (y+1) N + if m + 1 ≤ N then Um k (m+1) y (N - (m+1)) else 0 := by
  classical
  have h3 := card_filter_add_card_filter_not (s := univ.filter fun Q : Nat.Partition N => (∀ i ∈ Q.parts, i ≤ m + 1 ∨ k < i) ∧ Q.parts.countP (fun x => x ≤ m + 1) ≤ y + 1) (fun Q => m + 1 ∉ Q.parts)
  rw [filter_filter, filter_filter] at h3
  have e0 : Um k (m+1) (y+1) N = (univ.filter fun Q : Nat.Partition N => (∀ i ∈ Q.parts, i ≤ m + 1 ∨ k < i) ∧ Q.parts.countP (fun x => x ≤ m + 1) ≤ y + 1).card := by
    unfold Um; congr!
  rw [e0, ← h3]
  congr 1
  · unfold Um
    congr 1
    ext Q
    simp only [mem_filter, mem_univ, true_and]
    have hc : m + 1 ∉ Q.parts → Q.parts.countP (fun x => x ≤ m + 1) = Q.parts.countP (fun x => x ≤ m) := by
      intro h
      refine Multiset.countP_congr rfl fun x hx => ?_
      have : x ≠ m + 1 := fun e => h (e ▸ hx)
      simp only [eq_iff_iff]
      omega
    constructor
    · rintro ⟨⟨h1, h2⟩, h⟩
      rw [hc h] at h2
      refine ⟨fun i hi => ?_, h2⟩
      have : i ≠ m + 1 := fun e => h (e ▸ hi)
      have := h1 i hi; omega
    · rintro ⟨h1, h2⟩
      have h : m + 1 ∉ Q.parts := fun h => by have := h1 _ h; omega
      refine ⟨⟨fun i hi => ?_, by rw [hc h]; exact h2⟩, h⟩
      have := h1 i hi; omega
  · split_ifs with h
    · have h5 := card_addM N (m+1) {m+1} (by simp) (by simp) h (fun Q => (∀ i ∈ Q.parts, i ≤ m + 1 ∨ k < i) ∧ Q.parts.countP (fun x => x ≤ m + 1) ≤ y + 1)
      have h6 : (univ.filter fun Q : Nat.Partition N => ((∀ i ∈ Q.parts, i ≤ m + 1 ∨ k < i) ∧ Q.parts.countP (fun x => x ≤ m + 1) ≤ y + 1) ∧ ¬ (m + 1 ∉ Q.parts)) =
          univ.filter fun Q : Nat.Partition N => ({m+1} : Multiset ℕ) ≤ Q.parts ∧ ((∀ i ∈ Q.parts, i ≤ m + 1 ∨ k < i) ∧ Q.parts.countP (fun x => x ≤ m + 1) ≤ y + 1) := by
        ext Q; simp [and_comm]
      rw [h6, h5]
      unfold Um
      congr 1
      ext Q
      simp only [mem_filter, mem_univ, true_and]
      show ((∀ i ∈ ({m+1} : Multiset ℕ) + Q.parts, i ≤ m + 1 ∨ k < i) ∧ (({m+1} : Multiset ℕ) + Q.parts).countP (fun x => x ≤ m + 1) ≤ y + 1) ↔ _
      rw [Multiset.countP_add]
      have : ({m+1} : Multiset ℕ).countP (fun x => x ≤ m + 1) = 1 := by
        rw [Multiset.countP_eq_card.2]
        · simp
        · intro a ha; rw [Multiset.mem_singleton.1 ha]
      rw [this]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun i hi => h1 i (Multiset.mem_add.2 (Or.inr hi)), by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi => ?_, by omega⟩
        rcases Multiset.mem_add.1 hi with h3 | h3
        · rw [Multiset.mem_singleton.1 h3]; exact Or.inl le_rfl
        · exact h1 i h3
    · rw [filter_false_of_mem]
      · simp
      · rintro Q _ ⟨_, h'⟩
        rw [not_not] at h'
        exact h (part_le N Q _ h')

noncomputable def GU (k m y : ℕ) : PowerSeries ℤ := PowerSeries.mk fun N => (Um k m y N : ℤ)

lemma GU_rec (k m y : ℕ) (hm : m + 1 < k) : GU k (m+1) (y+1) = GU k m (y+1) + PowerSeries.X ^ (m+1) * GU k (m+1) y := by
  ext N
  rw [map_add, PowerSeries.coeff_X_pow_mul']
  unfold GU
  simp only [PowerSeries.coeff_mk]
  rw [Um_rec k m y N hm]
  split_ifs <;> push_cast <;> ring

lemma H_rec (k m : ℕ) (hm : m + 1 < k) : GS {i | i ≤ m ∨ k < i} = (1 - PowerSeries.X ^ (m+1)) * GS {i | i ≤ m + 1 ∨ k < i} := by
  rw [← GS_rec _ (m+1) (by omega) (by simp)]
  congr 1
  ext i
  simp only [Set.mem_setOf_eq, Set.mem_diff, Set.mem_singleton_iff]
  omega

lemma cS_congr (S T : Set ℕ) (h : ∀ i, 0 < i → (i ∈ S ↔ i ∈ T)) : cS S = cS T := by
  classical
  funext N
  unfold cS
  congr 1
  ext Q
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h1 i hi => (h i (Q.parts_pos hi)).1 (h1 i hi), fun h1 i hi => (h i (Q.parts_pos hi)).2 (h1 i hi)⟩

/-- the Gaussian binomial identity -/
lemma GU_eq (k : ℕ) : ∀ s m y : ℕ, m + y = s → m < k →
    GU k m y = (∏ i ∈ range m, (1 - PowerSeries.X ^ (y + i + 1))) * GS {i | i ≤ m ∨ k < i} := by
  intro s
  induction s with
  | zero =>
    intro m y h hm
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ y = 0 := by omega
    rw [range_zero, prod_empty, one_mul]
    unfold GU GS
    congr 1
    funext N
    rw [Um_zero k 0 N 0 (by omega) (Or.inl rfl), cS_congr {i | i ≤ 0 ∨ k < i} {i | k < i}]
    intro i hi; simp only [Set.mem_setOf_eq]; omega
  | succ s ih =>
    intro m y h hm
    cases m with
    | zero =>
      rw [range_zero, prod_empty, one_mul]
      unfold GU GS
      congr 1
      funext N
      rw [Um_zero k 0 N y (by omega) (Or.inl rfl), cS_congr {i | i ≤ 0 ∨ k < i} {i | k < i}]
      intro i hi; simp only [Set.mem_setOf_eq]; omega
    | succ m =>
      cases y with
      | zero =>
        have h0 : ∀ m, m < k → GS {i | k < i} = (∏ i ∈ range m, (1 - PowerSeries.X ^ (0 + i + 1))) * GS {i | i ≤ m ∨ k < i} := by
          intro m
          induction m with
          | zero =>
            intro _
            rw [range_zero, prod_empty, one_mul]
            unfold GS
            congr 1
            funext N
            rw [cS_congr {i | i ≤ 0 ∨ k < i} {i | k < i}]
            intro i hi; simp only [Set.mem_setOf_eq]; omega
          | succ m ih2 =>
            intro hm
            rw [ih2 (by omega), H_rec k m hm, prod_range_succ, Nat.zero_add, mul_assoc]
        rw [← h0 _ hm]
        unfold GU GS
        congr 1
        funext N
        rw [Um_zero k _ N 0 (by omega) (Or.inr rfl)]
      | succ y =>
        rw [GU_rec k m y hm, ih m (y+1) (by omega) (by omega), ih (m+1) y (by omega) hm, H_rec k m hm]
        have e1 : ∏ i ∈ range (m+1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (y + i + 1)) = (∏ i ∈ range m, (1 - PowerSeries.X ^ (y + 1 + i + 1))) * (1 - PowerSeries.X ^ (y + 1)) := by
          rw [prod_range_succ']
          refine congrArg₂ _ (prod_congr rfl fun i _ => ?_) rfl
          congr 2; ring
        rw [e1, prod_range_succ]
        have e2 : (PowerSeries.X : PowerSeries ℤ) ^ (y + 1 + m + 1) = PowerSeries.X ^ (m+1) * PowerSeries.X ^ (y+1) := by rw [← pow_add]; congr 1; ring
        rw [e2]
        ring

lemma GS_remove (S : Set ℕ) (y : ℕ) : ∀ m : ℕ, (∀ i, i < m → y + i + 1 ∈ S) →
    GS (S \ {j | y < j ∧ j ≤ y + m}) = (∏ i ∈ range m, (1 - PowerSeries.X ^ (y + i + 1))) * GS S := by
  intro m
  induction m with
  | zero =>
    intro _
    rw [range_zero, prod_empty, one_mul]
    congr 1
    ext j
    simp only [Set.mem_diff, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩
  | succ m ih =>
    intro h
    rw [prod_range_succ, mul_comm (∏ i ∈ range m, _), mul_assoc, ← ih fun i hi => h i (by omega), ← GS_rec _ (y + m + 1) (by omega)]
    · congr 1
      ext j
      simp only [Set.mem_diff, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, by omega⟩
    · refine ⟨h m (by omega), ?_⟩
      simp only [Set.mem_setOf_eq]; omega

/-- few small parts ↔ avoiding an interval of sizes -/
lemma few_small (k y N : ℕ) (hk : 1 ≤ k) (hy : k ≤ y) : Um k (k-1) y N = cS ({i | i ≠ k} \ {j | y < j ∧ j ≤ y + (k-1)}) N := by
  have h1 := GU_eq k _ (k-1) y rfl (by omega)
  have h2 := GS_remove {i | i ≠ k} y (k-1) (fun i _ => by simp only [Set.mem_setOf_eq]; omega)
  have h3 : ({i | i ≤ k - 1 ∨ k < i} : Set ℕ) = {i | i ≠ k} := by
    ext i; simp only [Set.mem_setOf_eq]; omega
  rw [h3, ← h2] at h1
  have := congrArg (PowerSeries.coeff N) h1
  unfold GU GS at this
  simp only [PowerSeries.coeff_mk] at this
  exact_mod_cast this

def isMex {n : ℕ} (k : ℕ) (Q : Nat.Partition n) : Prop := 0 < k ∧ k ∉ Q.parts ∧ ∀ j, 0 < j → j < k → j ∈ Q.parts

lemma tri (b : ℕ) : (Icc 1 b).val.sum = b * (b + 1) / 2 := by
  have h : ∀ b, ∑ i ∈ Icc 1 b, i = ∑ i ∈ range (b+1), i := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ _ (b+1)]
  have h1 : (Icc 1 b).val.sum = ∑ i ∈ Icc 1 b, i := Finset.sum_val _
  rw [h1, h, sum_range_id, Nat.add_sub_cancel, mul_comm]

lemma ini_le {n : ℕ} (b : ℕ) (Q : Nat.Partition n) : (Icc 1 b).val ≤ Q.parts ↔ ∀ j, 0 < j → j ≤ b → j ∈ Q.parts := by
  rw [Multiset.le_iff_subset (Icc 1 b).nodup]
  constructor
  · intro h j h1 h2
    exact h ((mv _ _).2 (mem_Icc.2 ⟨h1, h2⟩))
  · intro h j hj
    have := mem_Icc.1 ((mv _ _).1 hj)
    exact h j this.1 this.2

open scoped Classical in
lemma card_ini (n b T : ℕ) (hT : T = b * (b + 1) / 2) (h : T ≤ n) : ((univ.filter fun Q : Nat.Partition n => ∀ j, 0 < j → j ≤ b → j ∈ Q.parts).card : ℝ) = pp (n - T) := by
  have h1 := card_addM n T (Icc 1 b).val (fun i hi => (mem_Icc.1 ((mv _ _).1 hi)).1) (by rw [tri, hT]) h (fun _ => True)
  have h2 : (univ.filter fun P : Nat.Partition n => (Icc 1 b).val ≤ P.parts ∧ True) = univ.filter fun Q : Nat.Partition n => ∀ j, 0 < j → j ≤ b → j ∈ Q.parts := by
    ext P; simp [ini_le]
  rw [← h2, h1]
  unfold pp
  simp

open scoped Classical in
/-- mex `k` and at most `Y` parts below `k` -/
noncomputable def Dm (n k Y : ℕ) : ℕ := (univ.filter fun Q : Nat.Partition n => isMex k Q ∧ Q.parts.countP (fun x => x < k) ≤ Y).card

open scoped Classical in
lemma Dm_eq (n k Y T : ℕ) (hk : 1 ≤ k) (hY : 2 * k ≤ Y) (hT : T = (k - 1) * k / 2) (h : T ≤ n) :
    Dm n k Y = cS ({i | i ≠ k} \ {j | Y - (k - 1) < j ∧ j ≤ Y - (k - 1) + (k-1)}) (n - T) := by
  rw [← few_small k (Y - (k-1)) (n - T) hk (by omega)]
  have h1 := card_addM n T (Icc 1 (k-1)).val (fun i hi => (mem_Icc.1 ((mv _ _).1 hi)).1) (by rw [tri, hT, Nat.sub_add_cancel hk]) h
    (fun Q => k ∉ Q.parts ∧ Q.parts.countP (fun x => x < k) ≤ Y)
  have e : Dm n k Y = (univ.filter fun P : Nat.Partition n => (Icc 1 (k-1)).val ≤ P.parts ∧ (k ∉ P.parts ∧ P.parts.countP (fun x => x < k) ≤ Y)).card := by
    unfold Dm
    congr 1
    ext P
    rw [mem_filter, mem_filter, ini_le]
    simp only [mem_univ, true_and]
    unfold isMex
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨fun j hj hj2 => h3 j hj (by omega), h2, h4⟩
    · rintro ⟨h1, h2, h4⟩
      exact ⟨⟨hk, h2, fun j hj hj2 => h1 j hj (by omega)⟩, h4⟩
  rw [e, h1]
  unfold Um
  congr 1
  ext Q
  simp only [mem_filter, mem_univ, true_and]
  show (k ∉ (Icc 1 (k-1)).val + Q.parts ∧ ((Icc 1 (k-1)).val + Q.parts).countP (fun x => x < k) ≤ Y) ↔ _
  have hc : (Icc 1 (k-1)).val.countP (fun x => x < k) = k - 1 := by
    rw [Multiset.countP_eq_card.2]
    · rw [card_val, Nat.card_Icc]; omega
    · intro a ha
      have := mem_Icc.1 ((mv _ _).1 ha); omega
  rw [Multiset.countP_add, hc, Multiset.mem_add, mv, mem_Icc]
  have hc2 : Q.parts.countP (fun x => x < k) = Q.parts.countP (fun x => x ≤ k - 1) :=
    Multiset.countP_congr rfl fun x _ => by simp only [eq_iff_iff]; omega
  rw [hc2]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, by omega⟩
    have : i ≠ k := fun e => h1 (Or.inr (e ▸ hi))
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by omega⟩
    rintro (h3 | h3)
    · omega
    · have := h1 k h3; omega

/-! ### Bonferroni -/

lemma alt_choose (e R : ℕ) : ∑ r ∈ range (R+1), (-1:ℤ) ^ r * (e.choose r : ℤ) = if e = 0 then 1 else (-1) ^ R * ((e-1).choose R : ℤ) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, ih]
    cases e with
    | zero => simp
    | succ e =>
      simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ]
      push_cast; ring

open scoped Classical in
noncomputable def Jr (k : ℕ) (A : Finset ℕ) (r N : ℕ) : ℕ := ∑ S ∈ A.powersetCard r, if S.val.sum ≤ N then cS {i | i ≠ k} (N - S.val.sum) else 0

open scoped Classical in
lemma Jr_eq (k : ℕ) (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) (hkA : k ∉ A) (r N : ℕ) :
    Jr k A r N = ∑ Q ∈ univ.filter (fun Q : Nat.Partition N => ∀ i ∈ Q.parts, i ∈ ({i | i ≠ k} : Set ℕ)), (A.filter fun i => i ∈ Q.parts).card.choose r := by
  have h1 : ∀ Q : Nat.Partition N, (A.filter fun i => i ∈ Q.parts).card.choose r = ∑ S ∈ A.powersetCard r, if S.val ≤ Q.parts then 1 else 0 := by
    intro Q
    rw [← card_powersetCard, sum_boole, Nat.cast_id]
    congr 1
    ext S
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨fun x hx => (mem_filter.1 (h1 hx)).1, h2⟩, ?_⟩
      rw [Multiset.le_iff_subset S.nodup]
      exact fun x hx => (mem_filter.1 (h1 ((mv _ _).1 hx))).2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun x hx => mem_filter.2 ⟨h1 hx, Multiset.subset_of_le h3 ((mv _ _).2 hx)⟩, h2⟩
  rw [sum_congr rfl fun Q _ => h1 Q, sum_comm]
  unfold Jr
  refine sum_congr rfl fun S hS => ?_
  have hSA := (mem_powersetCard.1 hS).1
  rw [sum_boole, Nat.cast_id, filter_filter]
  split_ifs with h
  · have h5 := card_addM N _ S.val (fun i hi => hA i (hSA ((mv _ _).1 hi))) rfl h (fun Q => ∀ i ∈ Q.parts, i ∈ ({i | i ≠ k} : Set ℕ))
    unfold cS
    have h6 : (univ.filter fun Q : Nat.Partition N => (∀ i ∈ Q.parts, i ∈ ({i | i ≠ k} : Set ℕ)) ∧ S.val ≤ Q.parts) = univ.filter fun Q : Nat.Partition N => S.val ≤ Q.parts ∧ ∀ i ∈ Q.parts, i ∈ ({i | i ≠ k} : Set ℕ) := by
      ext Q; simp only [mem_filter, mem_univ, true_and]; exact and_comm
    rw [h6, h5]
    congr 1
    ext Q
    simp only [mem_filter, mem_univ, true_and]
    show _ ↔ ∀ i ∈ S.val + Q.parts, i ∈ ({i | i ≠ k} : Set ℕ)
    constructor
    · intro h i hi
      rcases Multiset.mem_add.1 hi with h1 | h1
      · exact fun e => hkA (e ▸ hSA ((mv _ _).1 h1))
      · exact h i h1
    · intro h i hi; exact h i (Multiset.mem_add.2 (Or.inr hi))
  · rw [filter_false_of_mem]
    · simp
    · rintro Q _ ⟨_, h'⟩
      have := msum_le _ _ h'
      rw [Q.parts_sum] at this
      exact h this

open scoped Classical in
lemma bonf (k : ℕ) (A : Finset ℕ) (hA : ∀ i ∈ A, 0 < i) (hkA : k ∉ A) (N R : ℕ) :
    (0 : ℤ) ≤ (-1) ^ R * (∑ r ∈ range (R+1), (-1) ^ r * (Jr k A r N : ℤ) - cS ({i | i ≠ k} \ {j | j ∈ A}) N) := by
  have h1 : ∑ r ∈ range (R+1), (-1:ℤ) ^ r * (Jr k A r N : ℤ) = ∑ Q ∈ univ.filter (fun Q : Nat.Partition N => ∀ i ∈ Q.parts, i ∈ ({i | i ≠ k} : Set ℕ)),
      (if (A.filter fun i => i ∈ Q.parts).card = 0 then 1 else (-1) ^ R * (((A.filter fun i => i ∈ Q.parts).card-1).choose R : ℤ)) := by
    rw [sum_congr rfl fun Q _ => (alt_choose _ R).symm, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [Jr_eq k A hA hkA, Nat.cast_sum, mul_sum]
  have h2 : (cS ({i | i ≠ k} \ {j | j ∈ A}) N : ℤ) = ∑ Q ∈ univ.filter (fun Q : Nat.Partition N => ∀ i ∈ Q.parts, i ∈ ({i | i ≠ k} : Set ℕ)),
      (if (A.filter fun i => i ∈ Q.parts).card = 0 then 1 else 0) := by
    rw [sum_boole, filter_filter]
    unfold cS
    congr 2
    ext Q
    simp only [mem_filter, mem_univ, true_and, card_eq_zero, filter_eq_empty_iff]
    constructor
    · intro h
      exact ⟨fun i hi => (h i hi).1, fun i hi hi2 => (h i hi2).2 hi⟩
    · rintro ⟨h, h'⟩ i hi
      exact ⟨h i hi, fun hA => h' hA hi⟩
  rw [h1, h2, ← sum_sub_distrib, mul_sum]
  refine sum_nonneg fun Q _ => ?_
  split_ifs
  · simp
  · rw [sub_zero, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨R, rfl⟩, one_mul]
    positivity

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### mex: shifts -/

noncomputable def bb : ℝ := Real.sqrt (2 * κ)
noncomputable def ww (n : ℕ) : ℝ := Real.sqrt (Real.sqrt n)

lemma bb_pos : 0 < bb := Real.sqrt_pos.2 (by linarith [κ_pos])
lemma cc_bb : cc = 2 * bb := by
  have hp := Real.pi_pos
  have h1 := cc_pos
  have h2 := bb_pos
  rw [← sq_eq_sq₀ h1.le (by positivity)]
  unfold cc bb κ
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  ring
lemma ww_sq (n : ℕ) : ww n ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
lemma ww_four (n : ℕ) : ww n ^ 4 = n := by
  rw [show ww n ^ 4 = (ww n ^ 2) ^ 2 by ring, ww_sq, Real.sq_sqrt (by positivity)]
lemma ww_pos (n : ℕ) (h : 0 < n) : 0 < ww n := Real.sqrt_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast h))
lemma ss_ww (n : ℕ) : ss n = bb / ww n ^ 2 := by
  rw [ww_sq]; unfold ss bb; rw [Real.sqrt_div (by linarith [κ_pos])]
lemma ss_pos' (n : ℕ) (h : 0 < n) : 0 < ss n := by
  rw [ss_ww]; have := ww_pos n h; have := bb_pos; positivity
lemma ww_top : Tendsto ww atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
lemma ww_inv : Tendsto (fun n => 1 / ww n) atTop (𝓝 0) := ww_top.const_div_atTop 1

section filt
variable {l : Filter ℕ} (hl : l ≤ atTop)
include hl

lemma evpos : ∀ᶠ n in l, 0 < n := hl (eventually_gt_atTop 0)

lemma ratio_one (A : ℕ → ℕ) (h : Tendsto (fun n => ((A n : ℝ) - n) / ww n ^ 3) l (𝓝 0)) :
    Tendsto (fun n => (A n : ℝ) / n) l (𝓝 1) ∧ Tendsto A l atTop := by
  have h1 : Tendsto (fun n => (A n : ℝ) / n) l (𝓝 1) := by
    have := (h.mul (ww_inv.mono_left hl)).add_const 1
    rw [zero_mul, zero_add] at this
    refine this.congr' ?_
    filter_upwards [evpos hl] with n hn
    have hw := ww_pos n hn
    have h4 := ww_four n
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    rw [div_mul_div_comm, mul_one, ← pow_succ, h4, sub_div, div_self hn0]; ring
  refine ⟨h1, ?_⟩
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have := h1.pos_mul_atTop one_pos ((tendsto_natCast_atTop_atTop (R := ℝ)).mono_left hl)
  refine this.congr' ?_
  filter_upwards [evpos hl] with n hn
  have hn0 : (n:ℝ) ≠ 0 := by positivity
  field_simp

lemma pshift (A : ℕ → ℕ) (h : Tendsto (fun n => ((A n : ℝ) - n) / ww n ^ 3) l (𝓝 0)) :
    Tendsto (fun n => pp (A n) / pp n * Real.exp (-(ss n * ((A n : ℝ) - n)))) l (𝓝 1) := by
  obtain ⟨hr, htop⟩ := ratio_one hl A h
  have hb := bb_pos
  -- exponent error
  have hex : Tendsto (fun n => cc * (Real.sqrt (A n) - Real.sqrt n) - ss n * ((A n : ℝ) - n)) l (𝓝 0) := by
    have h2 := (h.pow 2).const_mul bb
    rw [zero_pow (by norm_num), mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [evpos hl] with n hn
    have hw := ww_pos n hn
    have h4 := ww_four n
    have hq := ww_sq n
    have hA : 0 ≤ Real.sqrt (A n) := Real.sqrt_nonneg _
    have hAq : Real.sqrt (A n) ^ 2 = A n := Real.sq_sqrt (by positivity)
    rw [cc_bb, ss_ww, ← hq]
    set a := Real.sqrt (A n)
    set b := ww n
    have e : 2 * bb * (a - b ^ 2) - bb / b ^ 2 * ((A n : ℝ) - n) = -(bb * (a - b ^ 2) ^ 2 / b ^ 2) := by
      rw [← hAq, ← h4]; field_simp; ring
    have e2 : (A n : ℝ) - n = (a - b ^ 2) * (a + b ^ 2) := by rw [← hAq, ← h4]; ring
    rw [e, e2, norm_neg, Real.norm_of_nonneg (by positivity), div_pow, mul_pow, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : (b ^ 2) ^ 2 ≤ (a + b ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc (a - b ^ 2) ^ 2 * (b ^ 3) ^ 2 = (a - b ^ 2) ^ 2 * (b ^ 2) ^ 2 * b ^ 2 := by ring
      _ ≤ (a - b ^ 2) ^ 2 * (a + b ^ 2) ^ 2 * b ^ 2 := by gcongr
  have hHR := hardy_ramanujan.mono_left hl
  have h1 := hardy_ramanujan.comp htop
  have h2 := (((h1.mul (hr.inv₀ one_ne_zero)).div hHR one_ne_zero).mul hex.rexp)
  simp only [one_mul, inv_one, div_one, Real.exp_zero] at h2
  refine h2.congr' ?_
  filter_upwards [evpos hl, htop.eventually_gt_atTop 0] with n hn hAn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hA0 : (0:ℝ) < A n := by exact_mod_cast hAn
  have hp1 := pp_pos n
  simp only [Function.comp, Pi.div_apply]
  rw [HR_eq, HR_eq, Real.exp_sub, mul_sub, Real.exp_sub, Real.exp_neg]
  have := Real.exp_pos (cc * Real.sqrt n)
  have := Real.exp_pos (cc * Real.sqrt (A n))
  have := Real.exp_pos (ss n * ((A n:ℝ) - n))
  field_simp

lemma psub (s : ℕ → ℕ) (h : Tendsto (fun n => (s n : ℝ) / ww n ^ 3) l (𝓝 0)) :
    (∀ᶠ n in l, s n < n) ∧ Tendsto (fun n => pp (n - s n) / pp n * Real.exp (ss n * s n)) l (𝓝 1) ∧
    Tendsto (fun n => (((n - s n : ℕ) : ℝ) - n) / ww n ^ 3) l (𝓝 0) := by
  have hlt : ∀ᶠ n in l, s n < n := by
    filter_upwards [evpos hl, h.eventually (gt_mem_nhds one_pos), (ww_top.mono_left hl).eventually_ge_atTop 1] with n hn h1 hw1
    have hw := ww_pos n hn
    rw [div_lt_one (by positivity)] at h1
    have h4 := ww_four n
    have : ww n ^ 3 ≤ ww n ^ 4 := pow_le_pow_right₀ hw1 (by norm_num)
    have h5 : (s n : ℝ) < n := by linarith
    exact_mod_cast h5
  have h3 : Tendsto (fun n => (((n - s n : ℕ) : ℝ) - n) / ww n ^ 3) l (𝓝 0) := by
    have := h.neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [hlt] with n hn
    rw [Nat.cast_sub hn.le]; ring
  refine ⟨hlt, ?_, h3⟩
  refine (pshift hl (fun n => n - s n) h3).congr' ?_
  filter_upwards [hlt] with n hn
  rw [Nat.cast_sub hn.le]
  congr 2; ring

end filt

lemma Fp_Ioc (M : ℕ) : ∀ N, M ≤ N → ∑ i ∈ Ioc M N, Fp i = pp N - pp M := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hN, sum_insert (by simp), ih]
    unfold Fp
    rw [if_neg (by omega : ¬ (N + 1 = 0)), ff_rec (N+1) (by omega), Nat.add_sub_cancel]; ring

lemma Fp_bounds (M N : ℕ) (h : M ≤ N) : ((N - M : ℕ) : ℝ) * Fp M ≤ pp N - pp M ∧ pp N - pp M ≤ ((N - M : ℕ) : ℝ) * Fp N := by
  rw [← Fp_Ioc M N h]
  constructor
  · have := card_nsmul_le_sum (Ioc M N) Fp (Fp M) fun i hi => Fp_mono (mem_Ioc.1 hi).1.le
    rwa [Nat.card_Ioc, nsmul_eq_mul] at this
  · have := sum_le_card_nsmul (Ioc M N) Fp (Fp N) fun i hi => Fp_mono (mem_Ioc.1 hi).2
    rwa [Nat.card_Ioc, nsmul_eq_mul] at this

lemma ceil_w (η : ℝ) (hη : 0 < η) : Tendsto (fun n : ℕ => ss n * (⌈η / ss n⌉₊ : ℝ)) atTop (𝓝 η) ∧
    Tendsto (fun n : ℕ => (⌈η / ss n⌉₊ : ℝ) / ww n ^ 3) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ss n * (⌈η / ss n⌉₊ : ℝ)) atTop (𝓝 η) := by
    have hu : Tendsto (fun n => η + ss n) atTop (𝓝 (η + 0)) := s_tendsto.const_add η
    rw [add_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hs := ss_pos' n hn
      have := Nat.le_ceil (η / ss n)
      rw [div_le_iff₀ hs] at this; linarith
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hs := ss_pos' n hn
      have := (Nat.ceil_lt_add_one (a := η / ss n) (by positivity)).le
      calc ss n * (⌈η / ss n⌉₊ : ℝ) ≤ ss n * (η / ss n + 1) := mul_le_mul_of_nonneg_left this hs.le
        _ = η + ss n := by field_simp
  refine ⟨h1, ?_⟩
  have h2 := (h1.mul ww_inv).div_const bb
  rw [mul_zero, zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hw := ww_pos n hn
  have hb := bb_pos
  rw [ss_ww]
  field_simp

lemma fplim : Tendsto (fun n => Fp n / (ss n * pp n)) atTop (𝓝 1) := by
  have hlow : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n : ℕ in atTop, 1 - 2 * η ≤ Fp n / (ss n * pp n) := by
    intro η hη hη1
    obtain ⟨w1, w2⟩ := ceil_w η hη
    obtain ⟨hlt, hlim, _⟩ := psub le_rfl _ w2
    have h1 : Tendsto (fun n : ℕ => pp (n - ⌈η / ss n⌉₊) / pp n) atTop (𝓝 (Real.exp (-η))) := by
      have := hlim.mul (w1.neg.rexp)
      rw [one_mul] at this
      refine this.congr fun n => ?_
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h2 := (h1.const_sub 1).div w1 hη.ne'
    have h3 : 1 - 2 * η < (1 - Real.exp (-η)) / η := by
      rw [lt_div_iff₀ hη]
      have := Real.abs_exp_sub_one_sub_id_le (x := -η) (by rw [abs_neg, abs_of_pos hη]; exact hη1.le)
      have := (abs_le.1 this).2
      nlinarith
    filter_upwards [h2.eventually (lt_mem_nhds h3), hlt, eventually_gt_atTop 0] with n h4 h5 hn
    have hs := ss_pos' n hn
    have hp := pp_pos n
    have hW : (0:ℝ) < ⌈η / ss n⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
    have hb := (Fp_bounds (n - ⌈η / ss n⌉₊) n (Nat.sub_le _ _)).2
    rw [show n - (n - ⌈η / ss n⌉₊) = ⌈η / ss n⌉₊ by omega] at hb
    refine h4.le.trans ?_
    simp only [Pi.div_apply]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_sub_div hp.ne']
    have : (pp n - pp (n - ⌈η / ss n⌉₊)) / pp n * (ss n * pp n) = (pp n - pp (n - ⌈η / ss n⌉₊)) * ss n := by field_simp
    rw [this]
    nlinarith
  have hup : ∀ η : ℝ, 0 < η → η < 1 → ∀ᶠ n : ℕ in atTop, Fp n / (ss n * pp n) ≤ 1 + 2 * η := by
    intro η hη hη1
    obtain ⟨w1, w2⟩ := ceil_w η hη
    have hA : Tendsto (fun n : ℕ => (((n + ⌈η / ss n⌉₊ : ℕ) : ℝ) - n) / ww n ^ 3) atTop (𝓝 0) := by
      refine w2.congr fun n => ?_
      push_cast; ring
    have hlim := pshift le_rfl _ hA
    have h1 : Tendsto (fun n : ℕ => pp (n + ⌈η / ss n⌉₊) / pp n) atTop (𝓝 (Real.exp η)) := by
      have := hlim.mul w1.rexp
      rw [one_mul] at this
      refine this.congr fun n => ?_
      rw [mul_assoc, ← Real.exp_add]
      have : -(ss n * (((n + ⌈η / ss n⌉₊ : ℕ) : ℝ) - n)) + ss n * (⌈η / ss n⌉₊ : ℝ) = 0 := by push_cast; ring
      rw [this, Real.exp_zero, mul_one]
    have h2 := (h1.sub_const 1).div w1 hη.ne'
    have h3 : (Real.exp η - 1) / η < 1 + 2 * η := by
      rw [div_lt_iff₀ hη]
      have := Real.abs_exp_sub_one_sub_id_le (x := η) (by rw [abs_of_pos hη]; exact hη1.le)
      have := (abs_le.1 this).2
      nlinarith
    filter_upwards [h2.eventually (gt_mem_nhds h3), eventually_gt_atTop 0] with n h4 hn
    have hs := ss_pos' n hn
    have hp := pp_pos n
    have hW : (0:ℝ) < ⌈η / ss n⌉₊ := by exact_mod_cast Nat.ceil_pos.2 (by positivity)
    have hb := (Fp_bounds n (n + ⌈η / ss n⌉₊) (by omega)).1
    rw [Nat.add_sub_cancel_left] at hb
    refine le_trans ?_ h4.le
    simp only [Pi.div_apply]
    rw [div_le_div_iff₀ (by positivity) (by positivity), div_sub_one hp.ne']
    have : (pp (n + ⌈η / ss n⌉₊) - pp n) / pp n * (ss n * pp n) = (pp (n + ⌈η / ss n⌉₊) - pp n) * ss n := by field_simp
    rw [this]
    nlinarith
  rw [tendsto_order]
  constructor
  · intro a ha
    have hη : 0 < min ((1 - a) / 4) (1/2) := by have : 0 < (1-a)/4 := by linarith
                                                positivity
    filter_upwards [hlow _ hη (by have := min_le_right ((1 - a) / 4) (1/2:ℝ); linarith)] with n hn
    have := min_le_left ((1 - a) / 4) (1/2:ℝ)
    linarith
  · intro a ha
    have hη : 0 < min ((a - 1) / 4) (1/2) := by have : 0 < (a-1)/4 := by linarith
                                                positivity
    filter_upwards [hup _ hη (by have := min_le_right ((a - 1) / 4) (1/2:ℝ); linarith)] with n hn
    have := min_le_left ((a - 1) / 4) (1/2:ℝ)
    linarith

section filt2
variable {l : Filter ℕ} (hl : l ≤ atTop)
include hl

lemma fsub (s : ℕ → ℕ) (h : Tendsto (fun n => (s n : ℝ) / ww n ^ 3) l (𝓝 0)) :
    Tendsto (fun n => Fp (n - s n) / (ss n * pp n) * Real.exp (ss n * s n)) l (𝓝 1) := by
  obtain ⟨hlt, h1, h2⟩ := psub hl s h
  obtain ⟨hr, htop⟩ := ratio_one hl _ h2
  have h3 := fplim.comp htop
  have h4 : Tendsto (fun n => ss (n - s n) / ss n) l (𝓝 1) := by
    have h5 : Tendsto (fun n => Real.sqrt ((((n - s n : ℕ) : ℝ) / n)⁻¹)) l (𝓝 1) := by
      have h6 := (Real.continuous_sqrt.tendsto (1:ℝ)).comp (by simpa using hr.inv₀ one_ne_zero : Tendsto (fun n => (((n - s n : ℕ) : ℝ) / n)⁻¹) l (𝓝 1))
      rw [Real.sqrt_one] at h6
      exact h6
    refine h5.congr' ?_
    filter_upwards [hlt, evpos hl] with n hn hn0
    have hA : 0 < n - s n := by omega
    have hA0 : (0:ℝ) < ((n - s n : ℕ):ℝ) := by exact_mod_cast hA
    have hn1 : (0:ℝ) < n := by exact_mod_cast hn0
    unfold ss
    have hk := κ_pos
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have h5 := (h3.mul h4).mul h1
  rw [one_mul, one_mul] at h5
  refine h5.congr' ?_
  filter_upwards [hlt, evpos hl] with n hn hn0
  have hA : 0 < n - s n := by omega
  have := ss_pos' _ hA
  have := ss_pos' n hn0
  have := pp_pos n
  have := pp_pos (n - s n)
  simp only [Function.comp]
  field_simp

end filt2

/-! ### the main count -/

lemma GG_eq (k N : ℕ) (hk : 1 ≤ k) (h : k ≤ N) : (cS {i | i ≠ k} N : ℝ) = pp N - pp (N - k) := by
  classical
  have h0 : ∀ M, (cS Set.univ M : ℝ) = pp M := by
    intro M; unfold cS pp; simp
  have h1 := cS_rec Set.univ k hk (Set.mem_univ _) N
  rw [if_pos h] at h1
  have h2 : (Set.univ \ {k} : Set ℕ) = {i | i ≠ k} := by ext i; simp
  rw [h2] at h1
  rw [← h0, ← h0, h1]; push_cast; ring

lemma Jr_bounds (n k Y T r : ℕ) (hk : 1 ≤ k) (hkY : k ≤ Y) (h : T + r * Y + k < n) :
    ((k-1).choose r : ℝ) * (k * Fp (n - (T + r * Y + k))) ≤ (Jr k (Ioc (Y - (k-1)) (Y - (k-1) + (k-1))) r (n - T) : ℝ) ∧
    (Jr k (Ioc (Y - (k-1)) (Y - (k-1) + (k-1))) r (n - T) : ℝ) ≤ ((k-1).choose r : ℝ) * (k * Fp (n - (T + r * (Y - k)))) := by
  set A := Ioc (Y - (k-1)) (Y - (k-1) + (k-1)) with hA
  have hcard : (A.powersetCard r).card = (k-1).choose r := by
    rw [card_powersetCard, hA, Nat.card_Ioc, Nat.add_sub_cancel_left]
  have hS : ∀ S ∈ A.powersetCard r, r * (Y - k) ≤ S.val.sum ∧ S.val.sum ≤ r * Y := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_powersetCard.1 hS
    have e : S.val.sum = ∑ i ∈ S, i := Finset.sum_val _
    rw [e]
    constructor
    · have := card_nsmul_le_sum S (fun i => i) (Y - k) fun i hi => by have := mem_Ioc.1 (h1 hi); omega
      rwa [h2, smul_eq_mul] at this
    · have := sum_le_card_nsmul S (fun i => i) Y fun i hi => by have := mem_Ioc.1 (h1 hi); omega
      rwa [h2, smul_eq_mul] at this
  have hterm : ∀ S ∈ A.powersetCard r, (k * Fp (n - (T + r * Y + k)) ≤ ((if S.val.sum ≤ n - T then cS {i | i ≠ k} (n - T - S.val.sum) else 0 : ℕ) : ℝ)) ∧
      ((if S.val.sum ≤ n - T then cS {i | i ≠ k} (n - T - S.val.sum) else 0 : ℕ) : ℝ) ≤ k * Fp (n - (T + r * (Y - k))) := by
    intro S hS'
    obtain ⟨h1, h2⟩ := hS S hS'
    rw [if_pos (by omega), GG_eq k _ hk (by omega)]
    have hb := Fp_bounds (n - T - S.val.sum - k) (n - T - S.val.sum) (Nat.sub_le _ _)
    rw [show n - T - S.val.sum - (n - T - S.val.sum - k) = k by omega] at hb
    have m1 : Fp (n - (T + r * Y + k)) ≤ Fp (n - T - S.val.sum - k) := Fp_mono (by omega)
    have m2 : Fp (n - T - S.val.sum) ≤ Fp (n - (T + r * (Y - k))) := Fp_mono (by omega)
    have hk0 : (0:ℝ) ≤ k := by positivity
    exact ⟨(mul_le_mul_of_nonneg_left m1 hk0).trans hb.1, hb.2.trans (mul_le_mul_of_nonneg_left m2 hk0)⟩
  unfold Jr
  rw [Nat.cast_sum]
  have q1 := card_nsmul_le_sum _ _ _ fun S hS => (hterm S hS).1
  have q2 := sum_le_card_nsmul _ _ _ fun S hS => (hterm S hS).2
  rw [hcard, nsmul_eq_mul] at q1 q2
  exact ⟨q1, q2⟩

lemma choose_lim (r : ℕ) : Tendsto (fun k : ℕ => ((k-1).choose r : ℝ) / (k:ℝ) ^ r) atTop (𝓝 (1 / (r.factorial : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : Tendsto (fun k : ℕ => ((k:ℝ) - 1 - r) / k) atTop (𝓝 1) := by
      have : Tendsto (fun k : ℕ => 1 - (1 + (r:ℝ)) / (k:ℝ)) atTop (𝓝 (1 - 0)) := (tendsto_const_div_atTop_nhds_zero_nat _).const_sub 1
      rw [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have : (k:ℝ) ≠ 0 := by positivity
      field_simp; ring
    have h2 := (ih.mul h1).div_const ((r:ℝ) + 1)
    have e : 1 / (r.factorial : ℝ) * 1 / ((r:ℝ) + 1) = 1 / ((r+1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast
      have : (r.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (r+1)] with k hk
    have hk0 : (k:ℝ) ≠ 0 := by have : 0 < k := by omega
                               positivity
    have hc := Nat.choose_succ_right_eq (k-1) r
    have hc' : ((k-1).choose (r+1) : ℝ) * ((r:ℝ)+1) = (k-1).choose r * ((k:ℝ) - 1 - r) := by
      have : (((k-1).choose (r+1) * (r+1) : ℕ) : ℝ) = (((k-1).choose r * (k - 1 - r) : ℕ) : ℝ) := by rw [hc]
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hr : (r:ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    linarith

section main
variable {l : Filter ℕ} (hl : l ≤ atTop) (k Y : ℕ → ℕ) (x ε : ℝ) (hx : 0 < x)
  (hk : Tendsto (fun n => (k n : ℝ) / ww n) l (𝓝 x)) (hY : Tendsto (fun n => ss n * Y n + Real.log (k n * ss n)) l (𝓝 ε))
include hl hx hk

lemma k_top : Tendsto k l atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine (hk.pos_mul_atTop hx (ww_top.mono_left hl)).congr' ?_
  filter_upwards [evpos hl] with n hn
  exact div_mul_cancel₀ _ (ww_pos n hn).ne'

lemma kss : Tendsto (fun n => k n * ss n * ww n) l (𝓝 (bb * x)) := by
  refine (hk.const_mul bb).congr' ?_
  filter_upwards [evpos hl] with n hn
  have := ww_pos n hn
  rw [ss_ww]; field_simp

lemma kss0 : Tendsto (fun n => k n * ss n) l (𝓝 0) := by
  have := (kss hl k x hx hk).mul (ww_inv.mono_left hl)
  rw [mul_zero] at this
  refine this.congr' ?_
  filter_upwards [evpos hl] with n hn
  have := ww_pos n hn
  field_simp

lemma kkss : Tendsto (fun n => k n * (k n * ss n)) l (𝓝 (bb * x ^ 2)) := by
  refine ((hk.pow 2).const_mul bb).congr' ?_
  filter_upwards [evpos hl] with n hn
  have := ww_pos n hn
  rw [ss_ww]; field_simp

lemma Tss : Tendsto (fun n => ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ)) l (𝓝 (bb * x ^ 2 / 2)) := by
  have := ((kkss hl k x hx hk).sub (kss0 hl k x hx hk)).div_const 2
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [(k_top hl k x hx hk).eventually_ge_atTop 1] with n hn
  have h2 : 2 ∣ (k n - 1) * k n := by
    have := Nat.even_mul_succ_self (k n - 1)
    rw [Nat.sub_add_cancel hn] at this
    exact this.two_dvd
  rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub hn]
  push_cast; ring

omit hx hk in
lemma over_w3 (f : ℕ → ℝ) (c : ℝ) (h : Tendsto (fun n => ss n * f n) l (𝓝 c)) : Tendsto (fun n => f n / ww n ^ 3) l (𝓝 0) := by
  have h2 := (h.mul (ww_inv.mono_left hl)).div_const bb
  rw [mul_zero, zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [evpos hl] with n hn
  have := ww_pos n hn
  have hb := bb_pos
  rw [ss_ww]; field_simp

include hY

lemma Yss_top : Tendsto (fun n => ss n * Y n) l atTop := by
  have h0 : Tendsto (fun n => k n * ss n) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨kss0 hl k x hx hk, ?_⟩
    filter_upwards [evpos hl, (k_top hl k x hx hk).eventually_ge_atTop 1] with n hn hk1
    have := ss_pos' n hn
    have : (0:ℝ) < k n := by exact_mod_cast hk1
    exact Set.mem_Ioi.2 (by positivity)
  have h1 := Real.tendsto_log_nhdsGT_zero.comp h0
  have h2 := hY.add_atTop (tendsto_neg_atBot_atTop.comp h1)
  refine h2.congr fun n => ?_
  simp only [Function.comp]; ring

lemma Yw : Tendsto (fun n => ss n * Y n / ww n) l (𝓝 0) := by
  have hlog : Tendsto (fun n => Real.log (ww n) / ww n) l (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (ww_top.mono_left hl))
  have hb := bb_pos
  have h1 := (kss hl k x hx hk).log (by positivity)
  have h2 := (((hY.sub h1).mul (ww_inv.mono_left hl)).add hlog)
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [evpos hl, (k_top hl k x hx hk).eventually_ge_atTop 1] with n hn hk1
  have hs := ss_pos' n hn
  have hw := ww_pos n hn
  have hk0 : (0:ℝ) < k n := by exact_mod_cast hk1
  rw [Real.log_mul (by positivity) hw.ne']
  field_simp
  ring

lemma Yw3 : Tendsto (fun n => (Y n : ℝ) / ww n ^ 3) l (𝓝 0) := by
  have h2 := (Yw hl k Y x ε hx hk hY).div_const bb
  rw [zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [evpos hl] with n hn
  have := ww_pos n hn
  have hb := bb_pos
  rw [ss_ww]; field_simp

lemma Yexp : Tendsto (fun n => k n * Real.exp (-(ss n * Y n))) l (𝓝 (bb * x ^ 2 * Real.exp (-ε))) := by
  refine ((kkss hl k x hx hk).mul hY.neg.rexp).congr' ?_
  filter_upwards [evpos hl, (k_top hl k x hx hk).eventually_ge_atTop 1] with n hn hk1
  have hs := ss_pos' n hn
  have hk0 : (0:ℝ) < k n := by exact_mod_cast hk1
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (by positivity)]
  field_simp

lemma Y_ge : ∀ᶠ n in l, 2 * k n ≤ Y n := by
  have h1 := (Yss_top hl k Y x ε hx hk hY).eventually_ge_atTop 1
  have h2 := (kss0 hl k x hx hk).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [h1, h2, evpos hl] with n a1 a2 hn
  have hs := ss_pos' n hn
  have : (2 * k n : ℝ) ≤ Y n := by
    by_contra hc
    push Not at hc
    nlinarith
  exact_mod_cast this

lemma Jr_lim (r : ℕ) : Tendsto (fun n => ww n * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) / pp n) l
    (𝓝 (bb * x * Real.exp (-(bb * x ^ 2 / 2)) * ((bb * x ^ 2 * Real.exp (-ε)) ^ r / r.factorial))) := by
  have hb := bb_pos
  have hkt := k_top hl k x hx hk
  have hT3 := over_w3 hl _ _ (Tss hl k x hx hk)
  have hY3 := Yw3 hl k Y x ε hx hk hY
  have hk3 : Tendsto (fun n => (k n : ℝ) / ww n ^ 3) l (𝓝 0) :=
    over_w3 hl (fun n => (k n:ℝ)) 0 ((kss0 hl k x hx hk).congr fun n => mul_comm _ _)
  set s1 : ℕ → ℕ := fun n => (k n - 1) * k n / 2 + r * Y n + k n with hs1
  set s2 : ℕ → ℕ := fun n => (k n - 1) * k n / 2 + r * (Y n - k n) with hs2
  have hYge := Y_ge hl k Y x ε hx hk hY
  have w1 : Tendsto (fun n => (s1 n : ℝ) / ww n ^ 3) l (𝓝 0) := by
    have := (hT3.add (hY3.const_mul (r:ℝ))).add hk3
    rw [mul_zero, add_zero, add_zero] at this
    refine this.congr fun n => ?_
    simp only [hs1]; push_cast; ring
  have w2 : Tendsto (fun n => (s2 n : ℝ) / ww n ^ 3) l (𝓝 0) := by
    have := hT3.add ((hY3.sub hk3).const_mul (r:ℝ))
    rw [sub_zero, mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [hYge] with n hn
    simp only [hs2]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; ring
  have f1 := fsub hl s1 w1
  have f2 := fsub hl s2 w2
  have hlt := (psub hl s1 w1).1
  -- prefactors
  have hC : Tendsto (fun n => ((k n - 1).choose r : ℝ) * Real.exp (-(ss n * Y n)) ^ r) l (𝓝 ((bb * x ^ 2 * Real.exp (-ε)) ^ r / r.factorial)) := by
    have h := ((choose_lim r).comp hkt).mul ((Yexp hl k Y x ε hx hk hY).pow r)
    rw [one_div, mul_comm, ← div_eq_mul_inv] at h
    refine h.congr' ?_
    filter_upwards [hkt.eventually_ge_atTop 1] with n hk1
    have hk0 : (0:ℝ) < k n := by exact_mod_cast hk1
    simp only [Function.comp]
    rw [mul_pow]; field_simp
  have hTe := (Tss hl k x hx hk).neg.rexp
  have hk0e := ((kss0 hl k x hx hk).neg).rexp
  have hk0e' := ((kss0 hl k x hx hk).const_mul (r:ℝ)).rexp
  rw [neg_zero, Real.exp_zero] at hk0e
  rw [mul_zero, Real.exp_zero] at hk0e'
  have hkw := kss hl k x hx hk
  have L1 : Tendsto (fun n => ww n * (((k n-1).choose r : ℝ) * (k n * Fp (n - s1 n))) / pp n) l
      (𝓝 (bb * x * Real.exp (-(bb * x ^ 2 / 2)) * ((bb * x ^ 2 * Real.exp (-ε)) ^ r / r.factorial))) := by
    have h := (((hkw.mul hTe).mul hC).mul hk0e).mul f1
    rw [mul_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [evpos hl] with n hn
    have hs := ss_pos' n hn
    have hp := pp_pos n
    have e : Real.exp (ss n * (s1 n : ℝ)) = Real.exp (ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ)) * Real.exp (ss n * Y n) ^ r * Real.exp (k n * ss n) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [hs1]; push_cast; ring
    rw [e, Real.exp_neg, Real.exp_neg, Real.exp_neg, inv_pow]
    have a1 := Real.exp_pos (ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ))
    have a2 := Real.exp_pos (ss n * Y n)
    have a3 := Real.exp_pos (k n * ss n)
    generalize Real.exp (ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ)) = E1 at *
    generalize Real.exp (ss n * Y n) = E2 at *
    generalize Real.exp (k n * ss n) = E3 at *
    field_simp
  have L2 : Tendsto (fun n => ww n * (((k n-1).choose r : ℝ) * (k n * Fp (n - s2 n))) / pp n) l
      (𝓝 (bb * x * Real.exp (-(bb * x ^ 2 / 2)) * ((bb * x ^ 2 * Real.exp (-ε)) ^ r / r.factorial))) := by
    have h := (((hkw.mul hTe).mul hC).mul hk0e').mul f2
    rw [mul_one, mul_one] at h
    refine h.congr' ?_
    filter_upwards [evpos hl, hYge] with n hn hYn
    have hs := ss_pos' n hn
    have hp := pp_pos n
    have e : Real.exp (r * (k n * ss n)) * Real.exp (ss n * (s2 n : ℝ)) = Real.exp (ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ)) * Real.exp (ss n * Y n) ^ r := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; simp only [hs2]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : k n ≤ Y n)]; ring
    have e' : Real.exp (ss n * (s2 n : ℝ)) = Real.exp (ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ)) * Real.exp (ss n * Y n) ^ r / Real.exp (r * (k n * ss n)) := by
      rw [eq_div_iff (Real.exp_pos _).ne', mul_comm, e]
    rw [e', Real.exp_neg, Real.exp_neg, inv_pow]
    have a1 := Real.exp_pos (ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ))
    have a2 := Real.exp_pos (ss n * Y n)
    have a3 := Real.exp_pos (r * (k n * ss n))
    generalize Real.exp (ss n * (((k n - 1) * k n / 2 : ℕ) : ℝ)) = E1 at *
    generalize Real.exp (ss n * Y n) = E2 at *
    generalize Real.exp (r * (k n * ss n)) = E3 at *
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L1 L2 ?_ ?_
  · filter_upwards [hlt, hYge, hkt.eventually_ge_atTop 1, evpos hl] with n h1 h2 h3 hn
    have hb := (Jr_bounds n (k n) (Y n) ((k n - 1) * k n / 2) r h3 (by omega) h1).1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (ww_pos n hn).le) (pp_pos n).le
  · filter_upwards [hlt, hYge, hkt.eventually_ge_atTop 1, evpos hl] with n h1 h2 h3 hn
    have hb := (Jr_bounds n (k n) (Y n) ((k n - 1) * k n / 2) r h3 (by omega) h1).2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb (ww_pos n hn).le) (pp_pos n).le

lemma Dm_lim : Tendsto (fun n => ww n * (Dm n (k n) (Y n) : ℝ) / pp n) l
    (𝓝 (bb * x * Real.exp (-(bb * x ^ 2 / 2)) * Real.exp (-(bb * x ^ 2 * Real.exp (-ε))))) := by
  have hb := bb_pos
  have hkt := k_top hl k x hx hk
  set z := bb * x ^ 2 * Real.exp (-ε) with hz
  set C := bb * x * Real.exp (-(bb * x ^ 2 / 2)) with hC
  have hC0 : 0 < C := by positivity
  have hT3 := over_w3 hl _ _ (Tss hl k x hx hk)
  have hlt := (psub hl _ hT3).1
  have hYge := Y_ge hl k Y x ε hx hk hY
  have hser : Tendsto (fun R => ∑ r ∈ range (R+1), C * ((-1:ℝ) ^ r * (z ^ r / r.factorial))) atTop (𝓝 (C * Real.exp (-z))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (-z)).mul_left C
    rw [← Real.exp_eq_exp_ℝ] at h
    have h2 := h.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun R => ?_
    simp only [Function.comp]
    refine sum_congr rfl fun r _ => ?_
    rw [neg_pow]; ring
  have hpart : ∀ R, Tendsto (fun n => ∑ r ∈ range (R+1), (-1:ℝ) ^ r * (ww n * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) / pp n)) l
      (𝓝 (∑ r ∈ range (R+1), C * ((-1:ℝ) ^ r * (z ^ r / r.factorial)))) := by
    intro R
    refine tendsto_finset_sum _ fun r _ => ?_
    have := (Jr_lim hl k Y x ε hx hk hY r).const_mul ((-1:ℝ)^r)
    rw [show (-1:ℝ) ^ r * (C * (z ^ r / r.factorial)) = C * ((-1:ℝ) ^ r * (z ^ r / r.factorial)) by ring] at this
    exact this
  have hbd : ∀ R, ∀ᶠ n in l, 0 ≤ (-1:ℝ) ^ R * (∑ r ∈ range (R+1), (-1:ℝ) ^ r * (ww n * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) / pp n) -
      ww n * (Dm n (k n) (Y n) : ℝ) / pp n) := by
    intro R
    filter_upwards [hlt, hYge, hkt.eventually_ge_atTop 1, evpos hl] with n h1 h2 h3 hn
    have hw := ww_pos n hn
    have hp := pp_pos n
    have hD := Dm_eq n (k n) (Y n) _ h3 h2 rfl h1.le
    have hbf := bonf (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) (fun i hi => by have := mem_Ioc.1 hi; omega)
      (by rw [mem_Ioc]; omega) (n - (k n - 1) * k n / 2) R
    have hset : ({j | j ∈ Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))} : Set ℕ) = {j | Y n - (k n - 1) < j ∧ j ≤ Y n - (k n - 1) + (k n-1)} := by
      ext j; simp only [Set.mem_setOf_eq, mem_Ioc]
    rw [hset, ← hD] at hbf
    have hbf' : (0:ℝ) ≤ (-1) ^ R * (∑ r ∈ range (R+1), (-1) ^ r * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) - Dm n (k n) (Y n)) := by
      exact_mod_cast hbf
    have e : (-1:ℝ) ^ R * (∑ r ∈ range (R+1), (-1:ℝ) ^ r * (ww n * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) / pp n) -
      ww n * (Dm n (k n) (Y n) : ℝ) / pp n) = ww n / pp n * ((-1) ^ R * (∑ r ∈ range (R+1), (-1) ^ r * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) - Dm n (k n) (Y n))) := by
      have : ∑ r ∈ range (R+1), (-1:ℝ) ^ r * (ww n * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) / pp n) =
          ww n / pp n * ∑ r ∈ range (R+1), (-1) ^ r * (Jr (k n) (Ioc (Y n - (k n-1)) (Y n - (k n-1) + (k n-1))) r (n - (k n - 1) * k n / 2) : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl fun r _ => by ring
      rw [this]; ring
    rw [e]; positivity
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨R0, hR0⟩ := (hser.eventually (lt_mem_nhds ha)).exists_forall_of_atTop
    have hodd := hbd (2 * R0 + 1)
    filter_upwards [hodd, (hpart (2 * R0 + 1)).eventually (lt_mem_nhds (hR0 (2 * R0 + 1) (by omega)))] with n h1 h2
    rw [Odd.neg_one_pow ⟨R0, rfl⟩] at h1
    linarith
  · intro a ha
    obtain ⟨R0, hR0⟩ := (hser.eventually (gt_mem_nhds ha)).exists_forall_of_atTop
    have heven := hbd (2 * R0)
    filter_upwards [heven, (hpart (2 * R0)).eventually (gt_mem_nhds (hR0 (2 * R0) (by omega)))] with n h1 h2
    rw [Even.neg_one_pow ⟨R0, by ring⟩] at h1
    linarith

end main

end QDist

namespace QDist
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### mex: large parts concentrate -/

lemma elt {x : ℝ} (h : x < 0) : Real.exp x < 1 := Real.exp_lt_one_iff.2 h

lemma fin_sum_map (n : ℕ) (Q : Nat.Partition n) (f : ℕ → ℝ) : ∑ i : Fin n, (Q.parts.count (i.1+1) : ℝ) * f (i.1+1) = (Q.parts.map f).sum := by
  rw [Finset.sum_multiset_map_count, Fin.sum_univ_eq_sum_range (fun i => (Q.parts.count (i+1) : ℝ) * f (i+1)) n]
  have h1 : ∑ i ∈ range n, (Q.parts.count (i+1) : ℝ) * f (i+1) = ∑ a ∈ Icc 1 n, (Q.parts.count a : ℝ) * f a := by
    rw [range_eq_Ico, sum_Ico_add' (fun a => (Q.parts.count a : ℝ) * f a) 0 n 1]
    congr 1
  rw [h1]
  symm
  have h2 : Q.parts.toFinset ⊆ Icc 1 n := by
    intro a ha
    have ha' := Multiset.mem_toFinset.1 ha
    exact mem_Icc.2 ⟨Q.parts_pos ha', part_le n Q a ha'⟩
  rw [sum_congr rfl fun a _ => nsmul_eq_mul _ _]
  refine sum_subset h2 fun a _ ha => ?_
  rw [Multiset.count_eq_zero.2 fun h => ha (Multiset.mem_toFinset.2 h)]; simp

lemma geom_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) : ∑ j ∈ range (n+1), x ^ j ≤ (1 - x)⁻¹ := by
  rw [← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun j _ => pow_nonneg h0 j

lemma gen_bound (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i : Fin n, f (i.1+1) < 0) :
    ∑ Q : Nat.Partition n, Real.exp ((Q.parts.map f).sum) ≤ ∏ i ∈ range n, (1 - Real.exp (f (i+1)))⁻¹ := by
  classical
  have h1 : ∀ Q : Nat.Partition n, Real.exp ((Q.parts.map f).sum) = ∏ i : Fin n, Real.exp (f (i.1+1)) ^ (Q.parts.count (i.1+1)) := by
    intro Q
    rw [← fin_sum_map, Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [← Real.exp_nat_mul]
  have h2 : ∏ i : Fin n, ∑ j ∈ range (n+1), Real.exp (f (i.1+1)) ^ j ≤ ∏ i ∈ range n, (1 - Real.exp (f (i+1)))⁻¹ := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => (1 - Real.exp (f (i+1)))⁻¹) n]
    refine prod_le_prod (fun i _ => sum_nonneg fun j _ => by positivity) fun i _ => ?_
    exact geom_le _ (Real.exp_pos _).le (elt (hf i)) n
  refine le_trans ?_ h2
  rw [prod_univ_sum]
  rw [sum_congr rfl fun Q _ => h1 Q]
  set F : Nat.Partition n → (Fin n → ℕ) := fun Q i => Q.parts.count (i.1+1) with hF
  have hinj : Function.Injective F := by
    intro Q Q' h
    refine Nat.Partition.ext (Multiset.ext.2 fun a => ?_)
    by_cases ha : 1 ≤ a ∧ a ≤ n
    · have := congrFun h ⟨a - 1, by omega⟩
      simp only [hF] at this
      rwa [Nat.sub_add_cancel ha.1] at this
    · rw [Multiset.count_eq_zero.2, Multiset.count_eq_zero.2]
      · intro hm; exact ha ⟨Q'.parts_pos hm, part_le n Q' a hm⟩
      · intro hm; exact ha ⟨Q.parts_pos hm, part_le n Q a hm⟩
  have h3 : ∑ Q : Nat.Partition n, ∏ i : Fin n, Real.exp (f (i.1+1)) ^ (Q.parts.count (i.1+1)) = ∑ v ∈ univ.image F, ∏ i : Fin n, Real.exp (f (i.1+1)) ^ (v i) := by
    rw [sum_image fun a _ b _ h => hinj h]
  rw [h3]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => prod_nonneg fun _ _ => by positivity
  intro v hv
  obtain ⟨Q, _, rfl⟩ := mem_image.1 hv
  rw [Fintype.mem_piFinset]
  intro i
  rw [mem_range, Nat.lt_succ_iff]
  simp only [hF]
  have h4 : Q.parts.count (i.1+1) ≤ Q.parts.card := Multiset.count_le_card _ _
  have h5 : Q.parts.card ≤ Q.parts.sum := by
    have := Multiset.card_nsmul_le_sum (s := Q.parts) (a := 1) fun x hx => Q.parts_pos hx
    simpa using this
  rw [Q.parts_sum] at h5
  omega

noncomputable def hiP {n : ℕ} (k : ℕ) (Q : Nat.Partition n) : ℕ := Q.parts.countP (fun x => k < x)

lemma map_sum (M : Multiset ℕ) (k : ℕ) (s θ : ℝ) : (M.map fun a : ℕ => -(s * a) + if k < a then θ else 0).sum = -(s * (M.sum : ℕ)) + θ * (M.countP (fun x => k < x) : ℕ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, Multiset.countP_cons]
    split_ifs <;> push_cast <;> ring

open scoped Classical in
lemma cherno (n k : ℕ) (s θ y : ℝ) (hs : 0 < s) (hθ : θ < s * (k+1)) (hkn : k ≤ n) (hsm : ∀ a : ℕ, k < a → |(Real.exp θ - 1) * bm (s * a)| ≤ 1/2) :
    ((univ.filter fun Q : Nat.Partition n => θ * y ≤ θ * hiP k Q).card : ℝ) ≤
      (Pf n s)⁻¹ * Real.exp (s * n) * Real.exp (-(θ * y) + (Real.exp θ - 1) * ∑ a ∈ Ioc k n, bm (s * a) + 2 * (Real.exp θ - 1) ^ 2 * ∑ a ∈ Ioc k n, bm (s * a) ^ 2) := by
  set f : ℕ → ℝ := fun a => -(s * a) + if k < a then θ else 0 with hf
  have hfneg : ∀ a : ℕ, 1 ≤ a → f a < 0 := by
    intro a ha
    have ha0 : (1:ℝ) ≤ a := by exact_mod_cast ha
    simp only [hf]
    split_ifs with h
    · have : (k:ℝ) + 1 ≤ a := by exact_mod_cast h
      nlinarith
    · nlinarith
  have hg := gen_bound n f fun i => hfneg _ (by omega)
  have hval : ∀ Q : Nat.Partition n, (Q.parts.map f).sum = -(s * n) + θ * hiP k Q := by
    intro Q
    simp only [hf]
    rw [map_sum, Q.parts_sum]; rfl
  have h1 : ((univ.filter fun Q : Nat.Partition n => θ * y ≤ θ * hiP k Q).card : ℝ) * Real.exp (-(s * n) + θ * y) ≤ ∑ Q : Nat.Partition n, Real.exp ((Q.parts.map f).sum) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun Q hQ => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le)
    rw [hval]
    have := (mem_filter.1 hQ).2
    exact Real.exp_le_exp.2 (by linarith)
  -- product
  have hprod : ∏ i ∈ range n, (1 - Real.exp (f (i+1)))⁻¹ ≤ (Pf n s)⁻¹ * Real.exp (∑ a ∈ Ioc k n, ((Real.exp θ - 1) * bm (s * a) + 2 * (Real.exp θ - 1) ^ 2 * bm (s * a) ^ 2)) := by
    have e : ∑ a ∈ Ioc k n, ((Real.exp θ - 1) * bm (s * a) + 2 * (Real.exp θ - 1) ^ 2 * bm (s * a) ^ 2) =
        ∑ i ∈ range n, if k < i + 1 then ((Real.exp θ - 1) * bm (s * (i+1:ℕ)) + 2 * (Real.exp θ - 1) ^ 2 * bm (s * (i+1:ℕ)) ^ 2) else 0 := by
      rw [range_eq_Ico, sum_Ico_add' (fun a : ℕ => if k < a then ((Real.exp θ - 1) * bm (s * a) + 2 * (Real.exp θ - 1) ^ 2 * bm (s * a) ^ 2) else 0) 0 n 1, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext a; simp only [mem_Ioc, mem_filter, mem_Ico]; omega
    rw [e, Real.exp_sum]
    unfold Pf
    rw [← prod_inv_distrib, ← prod_mul_distrib]
    refine prod_le_prod (fun i _ => inv_nonneg.2 (sub_nonneg.2 (Real.exp_le_one_iff.2 (hfneg _ (by omega)).le))) fun i hi => ?_
    have hsi : 0 < s * ((i+1:ℕ):ℝ) := by positivity
    have hq1 : Real.exp (-(s * ((i:ℝ)+1))) < 1 := elt (by push_cast at hsi; linarith)
    split_ifs with h
    · set v := (Real.exp θ - 1) * bm (s * ((i+1:ℕ):ℝ)) with hv
      have hv2 := abs_le.1 (hsm (i+1) h)
      rw [← hv] at hv2
      have hmu : bm (s * ((i+1:ℕ):ℝ)) * (1 - Real.exp (-(s * ((i:ℝ)+1)))) = Real.exp (-(s * ((i:ℝ)+1))) := by
        unfold bm
        have := em_pos _ hsi
        push_cast at this ⊢
        rw [Real.exp_neg]
        have h0 := Real.exp_pos (s * ((i:ℝ)+1))
        field_simp
      have hfac : 1 - Real.exp (f (i+1)) = (1 - Real.exp (-(s * ((i:ℝ)+1)))) * (1 - v) := by
        have : Real.exp (f (i+1)) = Real.exp (-(s * ((i:ℝ)+1))) * Real.exp θ := by
          simp only [hf]; rw [if_pos h, Real.exp_add]; push_cast; rfl
        rw [this, hv]
        linear_combination (Real.exp θ - 1) * hmu
      rw [hfac, mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by linarith))
      have h1v : 0 < 1 - v := by linarith [hv2.2]
      have e1 : (1 - v)⁻¹ = v / (1 - v) + 1 := by field_simp; ring
      rw [e1]
      refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
      have : v + 2 * (Real.exp θ - 1) ^ 2 * bm (s * ((i+1:ℕ):ℝ)) ^ 2 = v + 2 * v ^ 2 := by rw [hv]; ring
      rw [this, div_le_iff₀ h1v]
      nlinarith [mul_nonneg (sq_nonneg v) (by linarith [hv2.2] : 0 ≤ 1 - 2 * v)]
    · rw [Real.exp_zero, mul_one]
      simp only [hf]; rw [if_neg h, add_zero]; push_cast; exact le_rfl
  have h2 := h1.trans (hg.trans hprod)
  rw [← le_div_iff₀ (Real.exp_pos _)] at h2
  refine h2.trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, div_eq_mul_inv, ← Real.exp_neg, mul_assoc (Pf n s)⁻¹, ← Real.exp_add, mul_assoc (Pf n s)⁻¹, ← Real.exp_add]
  congr 2; ring

lemma expbound (s kk e sg S1 S2 L E : ℝ) (hs : 0 < s) (hk : 0 < kk) (he : 0 < e) (he1 : e ≤ 1) (hsg2 : sg * sg = 1) (hsga : |sg| = 1)
    (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2) (hM2' : S2 ≤ 1 / (s ^ 2 * kk)) (hM1 : |s * S1 + L| ≤ e / 16) (hM2 : |kk * s * (s * S1)| ≤ 1/16)
    (hσ : |E - 1 - sg * (e / 16 * (kk * s))| ≤ (sg * (e / 16 * (kk * s))) ^ 2) (hσ2 : |E - 1| ≤ 2 * |sg * (e / 16 * (kk * s))|) :
    -(sg * (e / 16 * (kk * s)) * ((-L + sg * e) / s)) + (E - 1) * S1 + 2 * (E - 1) ^ 2 * S2 ≤ -(e ^ 2 / 64 * kk) := by
  have hθa : |sg * (e / 16 * (kk * s))| = e / 16 * (kk * s) := by rw [abs_mul, hsga, one_mul, abs_of_pos (by positivity)]
  have t0 : sg * (e / 16 * (kk * s)) * ((-L + sg * e) / s) = sg * (e / 16 * kk) * (-L + sg * e) := by field_simp
  have t2 : sg * (s * S1 + L) ≤ e / 16 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, hsga, one_mul]; exact hM1
  have t3 : (E - 1 - sg * (e / 16 * (kk * s))) * S1 ≤ e ^ 2 / 256 * kk * (1/16) := by
    have q1 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hσ) hS1
    have q2 : (sg * (e / 16 * (kk * s))) ^ 2 * S1 = e ^ 2 / 256 * kk * (kk * s * (s * S1)) := by
      rw [mul_pow, show sg ^ 2 = 1 by rw [sq]; exact hsg2]; ring
    have q3 := (le_abs_self _).trans hM2
    rw [q2] at q1
    exact q1.trans (mul_le_mul_of_nonneg_left q3 (by positivity))
  have t4 : 2 * (E - 1) ^ 2 * S2 ≤ e ^ 2 / 32 * kk := by
    have q1 : (E - 1) ^ 2 ≤ (2 * (e / 16 * (kk * s))) ^ 2 := by
      rw [← sq_abs, ← hθa]; exact pow_le_pow_left₀ (abs_nonneg _) hσ2 2
    calc 2 * (E - 1) ^ 2 * S2 ≤ 2 * (2 * (e / 16 * (kk * s))) ^ 2 * (1 / (s ^ 2 * kk)) := by gcongr
      _ = e ^ 2 / 32 * kk := by field_simp; ring
  have t5 : e / 16 * kk * (sg * (s * S1 + L) - e) ≤ e / 16 * kk * (e / 16 - e) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t6 : 0 < e ^ 2 * kk := by positivity
  have t7 : -(sg * (e / 16 * kk) * (-L + sg * e)) + (E - 1) * S1 = e / 16 * kk * (sg * (s * S1 + L) - e) + (E - 1 - sg * (e / 16 * (kk * s))) * S1 := by
    linear_combination (-(e * e * kk / 16)) * hsg2
  rw [t0, t7]
  nlinarith only [t3, t4, t5, t6]

lemma one_sub_exp_le (u : ℝ) : 1 - Real.exp (-u) ≤ u := by have := Real.add_one_le_exp (-u); linarith

lemma bm_le (u : ℝ) (hu : 0 < u) : bm u ≤ 1 / u := by
  unfold bm
  have := Real.add_one_le_exp u
  exact one_div_le_one_div_of_le hu (by linarith)

lemma bm_val (u : ℝ) (hu : 0 < u) : bm u = Real.exp (-u) / (1 - Real.exp (-u)) := by
  unfold bm
  rw [Real.exp_neg]
  have := em_pos u hu
  have h0 := Real.exp_pos u
  have h1 : 1 - (Real.exp u)⁻¹ ≠ 0 := by
    have : (Real.exp u)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 hu)
    linarith
  field_simp

lemma M_upper (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 1 ≤ k) : ∀ n, k ≤ n → s * ∑ a ∈ Ioc k n, bm (s * a) ≤ -Real.log (1 - Real.exp (-(s * k))) + Real.log (1 - Real.exp (-(s * n))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hn, sum_insert (by simp), mul_add]
    have hn0 : (1:ℝ) ≤ n := by exact_mod_cast hk.trans hn
    have hsn : 0 < s * n := by positivity
    have hsn1 : 0 < s * ((n+1:ℕ):ℝ) := by positivity
    have A1 : 0 < 1 - Real.exp (-(s * n)) := sub_pos.2 (elt (by linarith))
    have A2 : 0 < 1 - Real.exp (-(s * ((n+1:ℕ):ℝ))) := sub_pos.2 (elt (by linarith))
    have hl := Real.one_sub_inv_le_log_of_pos (div_pos A2 A1)
    rw [Real.log_div A2.ne' A1.ne', inv_div] at hl
    have hk2 : s * bm (s * ((n+1:ℕ):ℝ)) ≤ 1 - (1 - Real.exp (-(s * n))) / (1 - Real.exp (-(s * ((n+1:ℕ):ℝ)))) := by
      rw [bm_val _ hsn1, one_sub_div A2.ne', ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ A2.le
      have e : Real.exp (-(s * n)) = Real.exp (-(s * ((n+1:ℕ):ℝ))) * Real.exp s := by rw [← Real.exp_add]; congr 1; push_cast; ring
      have := Real.add_one_le_exp s
      rw [e]
      nlinarith [Real.exp_pos (-(s * ((n+1:ℕ):ℝ)))]
    linarith

lemma M_lower (s : ℝ) (hs : 0 < s) (k : ℕ) : ∀ n, k ≤ n → -Real.log (1 - Real.exp (-(s * ((k+1:ℕ):ℝ)))) + Real.log (1 - Real.exp (-(s * ((n+1:ℕ):ℝ)))) ≤ s * ∑ a ∈ Ioc k n, bm (s * a) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hn, sum_insert (by simp), mul_add]
    have hsn : 0 < s * ((n+1:ℕ):ℝ) := by positivity
    have hsn1 : 0 < s * ((n+1+1:ℕ):ℝ) := by positivity
    have A1 : 0 < 1 - Real.exp (-(s * ((n+1:ℕ):ℝ))) := sub_pos.2 (elt (by linarith))
    have A2 : 0 < 1 - Real.exp (-(s * ((n+1+1:ℕ):ℝ))) := sub_pos.2 (elt (by linarith))
    have hl := Real.log_le_sub_one_of_pos (div_pos A2 A1)
    rw [Real.log_div A2.ne' A1.ne'] at hl
    have hk2 : (1 - Real.exp (-(s * ((n+1+1:ℕ):ℝ)))) / (1 - Real.exp (-(s * ((n+1:ℕ):ℝ)))) - 1 ≤ s * bm (s * ((n+1:ℕ):ℝ)) := by
      rw [bm_val _ hsn, div_sub_one A1.ne', ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ A1.le
      have e : Real.exp (-(s * ((n+1+1:ℕ):ℝ))) = Real.exp (-(s * ((n+1:ℕ):ℝ))) * Real.exp (-s) := by rw [← Real.exp_add]; congr 1; push_cast; ring
      have := one_sub_exp_le s
      rw [e]
      nlinarith [Real.exp_pos (-(s * ((n+1:ℕ):ℝ)))]
    linarith

lemma M2_le (s : ℝ) (hs : 0 < s) (k n : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) : ∑ a ∈ Ioc k n, bm (s * a) ^ 2 ≤ 1 / (s ^ 2 * k) := by
  have hk0 : (0:ℝ) < k := by exact_mod_cast hk
  have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : k ≠ 0) hn
  have h2 : ∑ a ∈ Ioc k n, bm (s * a) ^ 2 ≤ ∑ a ∈ Ioc k n, 1 / s ^ 2 * ((a:ℝ) ^ 2)⁻¹ := by
    refine sum_le_sum fun a ha => ?_
    have ha0 : (0:ℝ) < a := by have := (mem_Ioc.1 ha).1
                               exact_mod_cast (by omega : 0 < a)
    have hsa : 0 < s * a := by positivity
    have := pow_le_pow_left₀ (bm_pos _ hsa).le (bm_le _ hsa) 2
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [← mul_sum] at h2
  have h3 : (0:ℝ) ≤ (n:ℝ)⁻¹ := by positivity
  have h4 : 1 / s ^ 2 * ∑ a ∈ Ioc k n, ((a:ℝ) ^ 2)⁻¹ ≤ 1 / s ^ 2 * (k:ℝ)⁻¹ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine h2.trans (h4.trans (le_of_eq ?_))
  field_simp

lemma front : ∀ᶠ n : ℕ in atTop, (Pf n (ss n))⁻¹ * Real.exp (ss n * n) ≤ 14 * n * pp n := by
  have h1 := Z_lim.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num))
  have h2 := hardy_ramanujan.eventually (lt_mem_nhds (show (1/2:ℝ) < 1 by norm_num))
  have h3 := s_tendsto.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with n a1 a2 a3 hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hs := ss_pos' n hn
  have hPf : 0 < (Pf n (ss n))⁻¹ := inv_pos.2 (Pf_pos n _ hs)
  have hq : 2 ≤ Real.sqrt (2 * π / ss n) := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num) |>.2 (by norm_num : (2:ℝ) * 2 = 4), le_div_iff₀ hs]
    nlinarith [Real.pi_gt_three]
  have hE := Real.exp_pos (-(ss n * n))
  have b1 : (Pf n (ss n))⁻¹ * Real.exp (-(ss n * n)) ≤ 1 := by
    have : 0 < (Pf n (ss n))⁻¹ * Real.exp (-(ss n * n)) := by positivity
    nlinarith
  have hHR : HR n = Real.exp (cc * Real.sqrt n) / (4 * Real.sqrt 3 * n) := HR_eq n
  have hcc : cc * Real.sqrt n = ss n * n + ss n * n := by
    rw [cc_bb, ss_ww, ← ww_sq]
    have hw := ww_pos n hn
    have h4 := ww_four n
    rw [← h4]; field_simp; ring
  have hHRp : 0 < HR n := by rw [hHR]; positivity
  rw [lt_div_iff₀ hHRp] at a2
  have e : Real.exp (cc * Real.sqrt n) = HR n * (4 * Real.sqrt 3 * n) := by rw [hHR]; field_simp
  have h3s : Real.sqrt 3 ≤ 7/4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc (Pf n (ss n))⁻¹ * Real.exp (ss n * n) = ((Pf n (ss n))⁻¹ * Real.exp (-(ss n * n))) * Real.exp (cc * Real.sqrt n) := by
        rw [hcc, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 1 * Real.exp (cc * Real.sqrt n) := mul_le_mul_of_nonneg_right b1 (Real.exp_pos _).le
    _ = HR n * (4 * Real.sqrt 3 * n) := by rw [one_mul, e]
    _ ≤ (2 * pp n) * (4 * (7/4) * n) := by
        refine mul_le_mul (by linarith) ?_ (by positivity) (by have := pp_nonneg n; linarith)
        nlinarith
    _ = 14 * n * pp n := by ring

open scoped Classical in
noncomputable def Bad (sg e : ℝ) (n k : ℕ) : ℕ := (univ.filter fun Q : Nat.Partition n => sg * ((-Real.log (k * ss n) + sg * e) / ss n) ≤ sg * hiP k Q).card

section bad
variable {l : Filter ℕ} (hl : l ≤ atTop) (k : ℕ → ℕ) (x : ℝ) (hx : 0 < x)
  (hk : Tendsto (fun n => (k n : ℝ) / ww n) l (𝓝 x))
include hl hx hk

lemma k_le_n : ∀ᶠ n in l, k n ≤ n := by
  have h := (psub hl k (over_w3 hl (fun n => (k n:ℝ)) 0 ((kss0 hl k x hx hk).congr fun n => mul_comm _ _))).1
  exact h.mono fun n h => h.le

lemma M_lim : Tendsto (fun n => ss n * ∑ a ∈ Ioc (k n) n, bm (ss n * a) + Real.log (k n * ss n)) l (𝓝 0) := by
  have hkt := k_top hl k x hx hk
  have hk0 := kss0 hl k x hx hk
  have hlow : Tendsto (fun n => -Real.log (1 + 1 / (k n : ℝ)) + Real.log (1 - Real.exp (-(ss n * ((n+1:ℕ):ℝ))))) l (𝓝 (-Real.log (1 + 0) + Real.log (1 - 0))) := by
    refine Tendsto.add ?_ ?_
    · refine Tendsto.neg (Tendsto.log (Tendsto.const_add 1 ?_) (by norm_num))
      exact (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hkt))
    · refine Tendsto.log (Tendsto.const_sub 1 ?_) (by norm_num)
      have h1 : Tendsto (fun n : ℕ => bb * ww n ^ 2) l atTop :=
        ((ww_top.mono_left hl).comp tendsto_id |> fun h => (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp h).const_mul_atTop bb_pos
      refine Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_mono' l ?_ h1)
      filter_upwards [evpos hl] with n hn
      have hw := ww_pos n hn
      have h4 := ww_four n
      have hs := ss_pos' n hn
      have e : bb * ww n ^ 2 = ss n * n := by rw [ss_ww, ← h4]; field_simp
      rw [e]; push_cast; nlinarith
  rw [add_zero, sub_zero, Real.log_one, neg_zero, add_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hk0 ?_ ?_
  · filter_upwards [evpos hl, hkt.eventually_ge_atTop 1, k_le_n hl k x hx hk] with n hn h1 h2
    have hs := ss_pos' n hn
    have hk1 : (0:ℝ) < k n := by exact_mod_cast h1
    have hb := M_lower (ss n) hs (k n) n h2
    have h3 : Real.log (1 - Real.exp (-(ss n * ((k n+1:ℕ):ℝ)))) ≤ Real.log (ss n * ((k n+1:ℕ):ℝ)) := by
      refine Real.log_le_log (sub_pos.2 (elt ?_)) (one_sub_exp_le _)
      have : 0 < ss n * ((k n+1:ℕ):ℝ) := by positivity
      linarith
    have h4 : Real.log (ss n * ((k n+1:ℕ):ℝ)) = Real.log (k n * ss n) + Real.log (1 + 1 / (k n : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp
    linarith
  · filter_upwards [evpos hl, hkt.eventually_ge_atTop 1, k_le_n hl k x hx hk] with n hn h1 h2
    have hs := ss_pos' n hn
    have hk1 : (0:ℝ) < k n := by exact_mod_cast h1
    have hb := M_upper (ss n) hs (k n) h1 n h2
    have h3 : Real.log (1 - Real.exp (-(ss n * n))) ≤ 0 := by
      refine Real.log_nonpos (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) (by linarith [Real.exp_pos (-(ss n * n))])
      have : 0 ≤ ss n * n := by positivity
      linarith
    have h4 : Real.log (k n * ss n) - k n * ss n ≤ Real.log (1 - Real.exp (-(ss n * k n))) := by
      have e : Real.log (k n * ss n) - k n * ss n = Real.log (k n * ss n * Real.exp (-(ss n * k n))) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring
      rw [e]
      refine Real.log_le_log (by positivity) ?_
      have h5 := Real.add_one_le_exp (ss n * k n)
      have h6 : Real.exp (-(ss n * k n)) * Real.exp (ss n * k n) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-(ss n * k n))]
    linarith

lemma bad_lim (sg e : ℝ) (hsg : sg = 1 ∨ sg = -1) (he : 0 < e) (he1 : e ≤ 1) : Tendsto (fun n => ww n * (Bad sg e n (k n) : ℝ) / pp n) l (𝓝 0) := by
  classical
  have hkt := k_top hl k x hx hk
  have hk0 := kss0 hl k x hx hk
  have hM := M_lim hl k x hx hk
  have hsg2 : sg * sg = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  have hsga : |sg| = 1 := by rcases hsg with h | h <;> rw [h] <;> norm_num
  -- u·sM → 0
  have huM : Tendsto (fun n => (k n * ss n) * (ss n * ∑ a ∈ Ioc (k n) n, bm (ss n * a))) l (𝓝 0) := by
    have hpos : Tendsto (fun n => k n * ss n) l (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hk0, ?_⟩
      filter_upwards [evpos hl, hkt.eventually_ge_atTop 1] with n hn hk1
      have := ss_pos' n hn
      have : (0:ℝ) < k n := by exact_mod_cast hk1
      exact Set.mem_Ioi.2 (by positivity)
    have hlg : Tendsto (fun n => (k n * ss n) * Real.log (k n * ss n)) l (𝓝 0) := by
      have := (Real.continuous_mul_log.tendsto 0).comp hk0
      rw [zero_mul] at this
      exact this
    have := (hk0.mul hM).sub hlg
    rw [zero_mul, sub_zero] at this
    exact this.congr fun n => by ring
  -- decay
  have hdec : Tendsto (fun n => 14 * (ww n ^ 5 * Real.exp (-(e ^ 2 / 64 * (x / 2) * ww n)))) l (𝓝 0) := by
    have hc : 0 < e ^ 2 / 64 * (x / 2) := by positivity
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp ((ww_top.mono_left hl).const_mul_atTop hc)
    have h2 := h.const_mul (14 / (e ^ 2 / 64 * (x / 2)) ^ 5)
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp]
    rw [mul_pow]
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ hdec
  · exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) (pp_nonneg n)
  have hsmall := hM.eventually (Metric.ball_mem_nhds 0 (show 0 < e / 16 by positivity))
  have hsmall2 := huM.eventually (Metric.ball_mem_nhds 0 (show 0 < (1/16 : ℝ) by norm_num))
  filter_upwards [evpos hl, hkt.eventually_ge_atTop 1, k_le_n hl k x hx hk, hl front, hsmall, hsmall2, hk0.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)), hk.eventually (lt_mem_nhds (show x / 2 < x by linarith))]
    with n hn h1 h2 hfr hM1 hM2 hu1 hkx
  have hs := ss_pos' n hn
  have hw := ww_pos n hn
  have hp := pp_pos n
  have hkp : (0:ℝ) < k n := by exact_mod_cast h1
  set u := k n * ss n with hu
  have hup : 0 < u := by positivity
  set θ := sg * (e / 16 * u) with hθ
  set S1 := ∑ a ∈ Ioc (k n) n, bm (ss n * a) with hS1
  set S2 := ∑ a ∈ Ioc (k n) n, bm (ss n * a) ^ 2 with hS2
  rw [dist_zero_right, Real.norm_eq_abs] at hM1 hM2
  have hθa : |θ| = e / 16 * u := by rw [hθ, abs_mul, hsga, one_mul, abs_of_pos (by positivity)]
  have hθ1 : |θ| ≤ 1 := by rw [hθa]; nlinarith
  have hσ := Real.abs_exp_sub_one_sub_id_le hθ1
  have hσ2 : |Real.exp θ - 1| ≤ 2 * |θ| := Real.abs_exp_sub_one_le hθ1
  have hS1p : 0 ≤ S1 := sum_nonneg fun a ha => (bm_pos _ (by
    have := (mem_Ioc.1 ha).1
    have : (0:ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    positivity)).le
  have hsm : ∀ a : ℕ, k n < a → |(Real.exp θ - 1) * bm (ss n * a)| ≤ 1/2 := by
    intro a ha
    have hak : (k n : ℝ) ≤ a := by exact_mod_cast ha.le
    have ha0 : (0:ℝ) < a := by linarith
    have hsa : 0 < ss n * a := by positivity
    rw [abs_mul, abs_of_pos (bm_pos _ hsa)]
    have b1 := bm_le _ hsa
    have b2 : bm (ss n * a) ≤ 1 / u := b1.trans (one_div_le_one_div_of_le hup (by rw [hu]; nlinarith))
    calc |Real.exp θ - 1| * bm (ss n * a) ≤ (2 * |θ|) * (1 / u) := mul_le_mul hσ2 b2 (bm_pos _ hsa).le (by positivity)
      _ = e / 8 := by rw [hθa]; field_simp; ring
      _ ≤ 1/2 := by linarith
  have hθs : θ < ss n * (k n + 1) := by
    have : θ ≤ e / 16 * u := by rw [← hθa]; exact le_abs_self _
    have h3 : u = ss n * k n := by rw [hu]; ring
    nlinarith
  set y := (-Real.log u + sg * e) / ss n with hy
  have hch := cherno n (k n) (ss n) θ y hs hθs h2 hsm
  have hBad : (Bad sg e n (k n) : ℝ) = ((univ.filter fun Q : Nat.Partition n => θ * y ≤ θ * hiP (k n) Q).card : ℝ) := by
    unfold Bad
    congr 2
    ext Q
    simp only [mem_filter, mem_univ, true_and]
    rw [← hu, ← hy, hθ]
    have hc : 0 < e / 16 * u := by positivity
    constructor
    · intro h; nlinarith
    · intro h
      by_contra hc2
      push Not at hc2
      nlinarith
  rw [← hBad] at hch
  -- exponent
  have hexp : -(θ * y) + (Real.exp θ - 1) * S1 + 2 * (Real.exp θ - 1) ^ 2 * S2 ≤ -(e ^ 2 / 64 * k n) :=
    expbound (ss n) (k n) e sg S1 S2 (Real.log u) (Real.exp θ) hs hkp he he1 hsg2 hsga hS1p
      (sum_nonneg fun a _ => sq_nonneg _) (M2_le (ss n) hs (k n) n h1 h2) hM1.le hM2.le hσ hσ2
  have hexp2 : -(θ * y) + (Real.exp θ - 1) * S1 + 2 * (Real.exp θ - 1) ^ 2 * S2 ≤ -(e ^ 2 / 64 * (x / 2) * ww n) := by
    rw [lt_div_iff₀ hw] at hkx
    refine hexp.trans ?_
    have : e ^ 2 / 64 * (x / 2 * ww n) ≤ e ^ 2 / 64 * k n := mul_le_mul_of_nonneg_left hkx.le (by positivity)
    linarith
  have h4 := ww_four n
  have hfin : (Bad sg e n (k n) : ℝ) ≤ 14 * n * pp n * Real.exp (-(e ^ 2 / 64 * (x / 2) * ww n)) :=
    hch.trans (mul_le_mul hfr (Real.exp_le_exp.2 hexp2) (Real.exp_pos _).le (by positivity))
  rw [div_le_iff₀ hp]
  calc ww n * (Bad sg e n (k n) : ℝ) ≤ ww n * (14 * n * pp n * Real.exp (-(e ^ 2 / 64 * (x / 2) * ww n))) := mul_le_mul_of_nonneg_left hfin hw.le
    _ = _ := by rw [← h4]; ring

end bad

/-! ### summation over the mex -/

noncomputable def Ph (c x : ℝ) : ℝ := Real.exp (-(bb * c * x ^ 2)) / (2 * c)

lemma Ph_deriv (c : ℝ) (hc : 0 < c) (x : ℝ) : HasStrictDerivAt (Ph c) (-(bb * x * Real.exp (-(bb * c * x ^ 2)))) x := by
  have h1 : HasStrictDerivAt (fun x : ℝ => -(bb * c * x ^ 2)) (-(bb * c * (2 * x))) x := by
    have := ((hasStrictDerivAt_pow 2 x).const_mul (bb * c)).neg
    refine this.congr_deriv ?_
    norm_num
  have h2 := h1.exp.div_const (2 * c)
  refine h2.congr_deriv ?_
  field_simp

lemma Ph_diff (c : ℝ) (hc : 0 < c) {l : Filter ℕ} (hl : l ≤ atTop) (k : ℕ → ℕ) (x : ℝ) (hk : Tendsto (fun n => (k n : ℝ) / ww n) l (𝓝 x)) :
    Tendsto (fun n => ww n * (Ph c (((k n : ℝ) - 1) / ww n) - Ph c (k n / ww n))) l (𝓝 (bb * x * Real.exp (-(bb * c * x ^ 2)))) := by
  have h1 : Tendsto (fun n => ((k n : ℝ) - 1) / ww n) l (𝓝 x) := by
    have := hk.sub (ww_inv.mono_left hl)
    rw [sub_zero] at this
    exact this.congr fun n => by rw [sub_div]
  have h2 := (Ph_deriv c hc x).hasStrictFDerivAt.isLittleO.comp_tendsto (h1.prodMk_nhds hk)
  have h3 := h2.tendsto_div_nhds_zero
  have h4 := h3.neg.add_const (bb * x * Real.exp (-(bb * c * x ^ 2)))
  rw [neg_zero, zero_add] at h4
  refine h4.congr' ?_
  filter_upwards [evpos hl] with n hn
  have hw := ww_pos n hn
  simp only [Function.comp]
  have e : ((k n : ℝ) - 1) / ww n - k n / ww n = -(1 / ww n) := by ring
  rw [e]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply]
  field_simp
  ring

lemma sum_lim (E : ℕ → ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hE : ∀ l : Filter ℕ, l ≤ atTop → ∀ (k : ℕ → ℕ) (x : ℝ), 0 < x → Tendsto (fun n => (k n : ℝ) / ww n) l (𝓝 x) →
      Tendsto (fun n => ww n * E n (k n) / pp n) l (𝓝 (bb * x * Real.exp (-(bb * c * x ^ 2)))))
    (δ K : ℝ) (hδ : 0 < δ) (hδK : δ < K) :
    Tendsto (fun n => (∑ k ∈ Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊, E n k) / pp n) atTop (𝓝 (Ph c δ - Ph c K)) := by
  have hKp : 0 < K := hδ.trans hδK
  have hunif : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∀ k ∈ Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊,
      |ww n * E n k / pp n - ww n * (Ph c (((k : ℝ) - 1) / ww n) - Ph c (k / ww n))| ≤ η := by
    intro η hη
    by_contra hcon
    rw [not_eventually] at hcon
    set S := {n : ℕ | ¬ ∀ k ∈ Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊, |ww n * E n k / pp n - ww n * (Ph c (((k : ℝ) - 1) / ww n) - Ph c (k / ww n))| ≤ η} with hS
    have hne : (atTop ⊓ 𝓟 S : Filter ℕ).NeBot := by
      rw [← frequently_mem_iff_neBot]; exact hcon
    set U := Ultrafilter.of (atTop ⊓ 𝓟 S : Filter ℕ) with hU
    have hUle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 S := Ultrafilter.of_le _
    have hUt : (U : Filter ℕ) ≤ atTop := hUle.trans inf_le_left
    have hUS : ∀ᶠ n in (U : Filter ℕ), n ∈ S := (hUle.trans inf_le_right) (mem_principal_self S)
    have hex : ∀ n, ∃ k : ℕ, n ∈ S → (k ∈ Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊ ∧ η < |ww n * E n k / pp n - ww n * (Ph c (((k : ℝ) - 1) / ww n) - Ph c (k / ww n))|) := by
      intro n
      by_cases hn : n ∈ S
      · have hn' := hn
        simp only [hS, Set.mem_setOf_eq] at hn'
        push Not at hn'
        obtain ⟨k, h1, h2⟩ := hn'
        exact ⟨k, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨0, fun h => absurd h hn⟩
    choose k hkS using hex
    have hmem : ∀ᶠ n in (U : Filter ℕ), (k n : ℝ) / ww n ∈ Set.Icc δ K := by
      filter_upwards [hUS, evpos hUt] with n hn hn0
      have hw := ww_pos n hn0
      have h1 := mem_Ioc.1 (hkS n hn).1
      constructor
      · rw [le_div_iff₀ hw]; exact (Nat.lt_of_floor_lt h1.1).le
      · rw [div_le_iff₀ hw]; exact (Nat.le_floor_iff (by positivity)).1 h1.2
    obtain ⟨x, hx, hxl⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun n => (k n : ℝ) / ww n) (by
      rw [le_principal_iff]; exact hmem)
    have hkx : Tendsto (fun n => (k n : ℝ) / ww n) (U : Filter ℕ) (𝓝 x) := hxl
    have hx0 : 0 < x := lt_of_lt_of_le hδ hx.1
    have hlim := ((hE U hUt k x hx0 hkx).sub (Ph_diff c hc hUt k x hkx)).abs
    rw [sub_self, abs_zero] at hlim
    obtain ⟨n, h1, h2⟩ := ((hlim.eventually (gt_mem_nhds hη)).and hUS).exists
    exact absurd (hkS n h2).2 (not_lt.2 h1.le)
  have hfl : ∀ a : ℝ, 0 ≤ a → Tendsto (fun n => (⌊a * ww n⌋₊ : ℝ) / ww n) atTop (𝓝 a) := fun a ha =>
    (tendsto_nat_floor_mul_div_atTop ha).comp ww_top
  have hcont : ∀ a : ℝ, 0 ≤ a → Tendsto (fun n => Ph c ((⌊a * ww n⌋₊ : ℝ) / ww n)) atTop (𝓝 (Ph c a)) := fun a ha =>
    ((Ph_deriv c hc a).hasDerivAt.continuousAt.tendsto).comp (hfl a ha)
  have hmain := (hcont δ hδ.le).sub (hcont K hKp.le)
  have hdiff : Tendsto (fun n => (∑ k ∈ Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊, E n k) / pp n - (Ph c ((⌊δ * ww n⌋₊ : ℝ) / ww n) - Ph c ((⌊K * ww n⌋₊ : ℝ) / ww n))) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop']
    intro η hη
    obtain ⟨N, hN⟩ := ((hunif (η / (2 * K)) (by positivity)).and (eventually_gt_atTop 0)).exists_forall_of_atTop
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, hn0⟩ := hN n hn.le
    have hw := ww_pos n hn0
    have hp := pp_pos n
    rw [dist_zero_right, Real.norm_eq_abs]
    have tele : ∀ a b : ℕ, a ≤ b → ∑ k ∈ Ioc a b, (Ph c (((k : ℝ) - 1) / ww n) - Ph c (k / ww n)) = Ph c (a / ww n) - Ph c (b / ww n) := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hb, sum_insert (by simp), ih]
        push_cast
        rw [add_sub_cancel_right]; ring
    have hab : ⌊δ * ww n⌋₊ ≤ ⌊K * ww n⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_right hδK.le hw.le)
    rw [← tele _ _ hab, sum_div, ← sum_sub_distrib]
    have hterm : ∀ k ∈ Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊, |E n k / pp n - (Ph c (((k : ℝ) - 1) / ww n) - Ph c (k / ww n))| ≤ η / (2 * K) / ww n := by
      intro k hk
      have h2 := h1 k hk
      rw [mul_div_assoc, ← mul_sub, abs_mul, abs_of_pos hw] at h2
      rw [le_div_iff₀ hw]; linarith
    have hcard : ((Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊).card : ℝ) ≤ K * ww n := by
      rw [Nat.card_Ioc]
      have : ((⌊K * ww n⌋₊ - ⌊δ * ww n⌋₊ : ℕ) : ℝ) ≤ ⌊K * ww n⌋₊ := by exact_mod_cast Nat.sub_le _ _
      exact this.trans (Nat.floor_le (by positivity))
    calc _ ≤ ∑ k ∈ Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊, |E n k / pp n - (Ph c (((k : ℝ) - 1) / ww n) - Ph c (k / ww n))| := abs_sum_le_sum_abs _ _
      _ ≤ (Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊).card • (η / (2 * K) / ww n) := sum_le_card_nsmul _ _ _ hterm
      _ = ((Ioc ⌊δ * ww n⌋₊ ⌊K * ww n⌋₊).card : ℝ) * (η / (2 * K) / ww n) := nsmul_eq_mul _ _
      _ ≤ (K * ww n) * (η / (2 * K) / ww n) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = η / 2 := by field_simp
      _ < η := by linarith
  have := hdiff.add hmain
  rw [zero_add] at this
  exact this.congr fun n => by ring

noncomputable def Yp (e : ℝ) (n k : ℕ) : ℕ := ⌈(-Real.log (k * ss n) + e) / ss n⌉₊

lemma Yp_lim (e : ℝ) {l : Filter ℕ} (hl : l ≤ atTop) (k : ℕ → ℕ) (x : ℝ) (hx : 0 < x) (hk : Tendsto (fun n => (k n : ℝ) / ww n) l (𝓝 x)) :
    Tendsto (fun n => ss n * Yp e n (k n) + Real.log (k n * ss n)) l (𝓝 e) := by
  have hu : Tendsto (fun n => e + ss n) l (𝓝 (e + 0)) := (s_tendsto.mono_left hl).const_add e
  rw [add_zero] at hu
  have hkt := k_top hl k x hx hk
  have h0 : Tendsto (fun n => k n * ss n) l (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨kss0 hl k x hx hk, ?_⟩
    filter_upwards [evpos hl, hkt.eventually_ge_atTop 1] with n hn hk1
    have := ss_pos' n hn
    have : (0:ℝ) < k n := by exact_mod_cast hk1
    exact Set.mem_Ioi.2 (by positivity)
  have hlog := (Real.tendsto_log_nhdsGT_zero.comp h0).eventually_le_atBot e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [evpos hl] with n hn
    have hs := ss_pos' n hn
    have := Nat.le_ceil ((-Real.log (k n * ss n) + e) / ss n)
    rw [div_le_iff₀ hs] at this
    unfold Yp; linarith
  · filter_upwards [evpos hl, hlog] with n hn h1
    have hs := ss_pos' n hn
    simp only [Function.comp] at h1
    have := (Nat.ceil_lt_add_one (a := (-Real.log (k n * ss n) + e) / ss n) (div_nonneg (by linarith) hs.le)).le
    have h2 := mul_le_mul_of_nonneg_left this hs.le
    have e1 : ss n * ((-Real.log (k n * ss n) + e) / ss n + 1) = -Real.log (k n * ss n) + e + ss n := by field_simp
    rw [e1] at h2
    unfold Yp; linarith

lemma Eup_lim (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (l : Filter ℕ) (hl : l ≤ atTop) (k : ℕ → ℕ) (x : ℝ) (hx : 0 < x) (hk : Tendsto (fun n => (k n : ℝ) / ww n) l (𝓝 x)) :
    Tendsto (fun n => ww n * ((Dm n (k n) (Yp e n (k n)) : ℝ) + Bad 1 e n (k n)) / pp n) l (𝓝 (bb * x * Real.exp (-(bb * (1/2 + Real.exp (-e)) * x ^ 2)))) := by
  have h := (Dm_lim hl k (fun n => Yp e n (k n)) x e hx hk (Yp_lim e hl k x hx hk)).add (bad_lim hl k x hx hk 1 e (Or.inl rfl) he he1)
  rw [add_zero, mul_assoc (bb * x), ← Real.exp_add, show -(bb * x ^ 2 / 2) + -(bb * x ^ 2 * Real.exp (-e)) = -(bb * (1/2 + Real.exp (-e)) * x ^ 2) by ring] at h
  exact h.congr fun n => by ring

lemma Elo_lim (e : ℝ) (he : 0 < e) (he1 : e ≤ 1) (l : Filter ℕ) (hl : l ≤ atTop) (k : ℕ → ℕ) (x : ℝ) (hx : 0 < x) (hk : Tendsto (fun n => (k n : ℝ) / ww n) l (𝓝 x)) :
    Tendsto (fun n => ww n * ((Dm n (k n) (Yp (-e) n (k n)) : ℝ) - Bad (-1) (e/2) n (k n)) / pp n) l (𝓝 (bb * x * Real.exp (-(bb * (1/2 + Real.exp e) * x ^ 2)))) := by
  have h := (Dm_lim hl k (fun n => Yp (-e) n (k n)) x (-e) hx hk (Yp_lim (-e) hl k x hx hk)).sub (bad_lim hl k x hx hk (-1) (e/2) (Or.inr rfl) (by linarith) (by linarith))
  rw [sub_zero, mul_assoc (bb * x), ← Real.exp_add, neg_neg, show -(bb * x ^ 2 / 2) + -(bb * x ^ 2 * Real.exp e) = -(bb * (1/2 + Real.exp e) * x ^ 2) by ring] at h
  exact h.congr fun n => by ring

open OMA.S_oeis_a325434

lemma mf {α : Type*} [Fintype α] (p : α → Prop) (inst : DecidablePred p) (x : α) : x ∈ @Finset.filter α p inst univ ↔ p x := by
  simp only [Finset.mem_filter, mem_univ, true_and]

lemma mex_unique {n : ℕ} (Q : Nat.Partition n) (j k : ℕ) (hj : isMex j Q) (hk : isMex k Q) : j = k := by
  rcases Nat.lt_trichotomy j k with h | h | h
  · exact absurd (hk.2.2 j hj.1 h) hj.2.1
  · exact h
  · exact absurd (hj.2.2 k hk.1 h) hk.2.1

open scoped Classical in
lemma upper (n : ℕ) (e : ℝ) (A B : ℕ) (hA : A * (A+1) / 2 ≤ n) (hB : B * (B+1) / 2 ≤ n) :
    (a n : ℝ) ≤ ∑ k ∈ Ioc A B, ((Dm n k (Yp e n k) : ℝ) + Bad 1 e n k) + (pp n - pp (n - A * (A+1) / 2)) + pp (n - B * (B+1) / 2) := by
  have hsub : (univ.filter (fun p : Nat.Partition n => ∃ k ∈ Finset.range (n + 1), 0 < k ∧ k ∉ p.parts ∧ (∀ j ∈ Finset.range k, 0 < j → j ∈ p.parts) ∧
      Multiset.countP (fun x => x < k) p.parts < Multiset.countP (fun x => k < x) p.parts)) ⊆
      ((Ioc A B).biUnion fun k => (univ.filter fun Q : Nat.Partition n => isMex k Q ∧ Q.parts.countP (fun x => x < k) ≤ Yp e n k) ∪
        (univ.filter fun Q : Nat.Partition n => (1:ℝ) * ((-Real.log (k * ss n) + 1 * e) / ss n) ≤ 1 * hiP k Q)) ∪
      (univ.filter fun Q : Nat.Partition n => ¬ ∀ j, 0 < j → j ≤ A → j ∈ Q.parts) ∪ (univ.filter fun Q : Nat.Partition n => ∀ j, 0 < j → j ≤ B → j ∈ Q.parts) := by
    intro Q hQ
    obtain ⟨k, _, hk0, hkQ, hj, hlt⟩ := (mf _ _ _).1 hQ
    by_cases hkA : k ≤ A
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun h => hkQ (h k hk0 hkA)⟩))
    by_cases hkB : B < k
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun j h0 h1 => hj j (mem_range.2 (by omega)) h0⟩)
    refine mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨k, mem_Ioc.2 ⟨by omega, by omega⟩, ?_⟩))
    by_cases hlo : Q.parts.countP (fun x => x < k) ≤ Yp e n k
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, ⟨hk0, hkQ, fun j h0 h1 => hj j (mem_range.2 h1) h0⟩, hlo⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
      rw [one_mul, one_mul, one_mul]
      have h1 : Yp e n k ≤ hiP k Q := by unfold hiP; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h1 := (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_biUnion_le.trans (sum_le_sum fun k _ => card_union_le _ _)) _)) _))
  have h2 : (a n : ℝ) ≤ ∑ k ∈ Ioc A B, ((Dm n k (Yp e n k) : ℝ) + Bad 1 e n k) + ((univ.filter fun Q : Nat.Partition n => ¬ ∀ j, 0 < j → j ≤ A → j ∈ Q.parts).card : ℝ) +
      ((univ.filter fun Q : Nat.Partition n => ∀ j, 0 < j → j ≤ B → j ∈ Q.parts).card : ℝ) := by
    unfold a Dm Bad
    refine le_trans (Nat.cast_le.2 (le_trans (le_of_eq ?_) h1)) (le_of_eq ?_)
    · congr!
    · push_cast; rfl
  have h3 := card_ini n A _ rfl hA
  have h4 := card_ini n B _ rfl hB
  have h5 := card_filter_add_card_filter_not (s := (univ : Finset (Nat.Partition n))) (fun Q => ∀ j, 0 < j → j ≤ A → j ∈ Q.parts)
  have h6 : ((univ.filter fun Q : Nat.Partition n => ∀ j, 0 < j → j ≤ A → j ∈ Q.parts).card : ℝ) + ((univ.filter fun Q : Nat.Partition n => ¬ ∀ j, 0 < j → j ≤ A → j ∈ Q.parts).card : ℝ) = pp n := by
    unfold pp
    rw [← card_univ]
    exact_mod_cast h5
  rw [h4] at h2
  rw [h3] at h6
  linarith

open scoped Classical in
lemma lower (n : ℕ) (e : ℝ) (A B : ℕ) (hBn : B ≤ n) (hn : 0 < n) (he : 0 < e) (hs2 : ss n ≤ e / 2) (hpos : ∀ k ∈ Ioc A B, Real.log (k * ss n) ≤ -e) :
    ∑ k ∈ Ioc A B, ((Dm n k (Yp (-e) n k) : ℝ) - Bad (-1) (e/2) n k) ≤ a n := by
  have hs := ss_pos' n hn
  set W : ℕ → Finset (Nat.Partition n) := fun k => univ.filter fun Q : Nat.Partition n => isMex k Q ∧ Multiset.countP (fun x => x < k) Q.parts < Multiset.countP (fun x => k < x) Q.parts with hW
  have h1 : ∀ k ∈ Ioc A B, (Dm n k (Yp (-e) n k) : ℝ) - Bad (-1) (e/2) n k ≤ (W k).card := by
    intro k hk
    have hsub : (univ.filter fun Q : Nat.Partition n => isMex k Q ∧ Q.parts.countP (fun x => x < k) ≤ Yp (-e) n k) ⊆
        W k ∪ (univ.filter fun Q : Nat.Partition n => (-1:ℝ) * ((-Real.log (k * ss n) + (-1) * (e/2)) / ss n) ≤ (-1) * hiP k Q) := by
      intro Q hQ
      obtain ⟨hm, hlo⟩ := (mem_filter.1 hQ).2
      by_cases h : (hiP k Q : ℝ) ≤ (-Real.log (k * ss n) + (-1) * (e/2)) / ss n
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, by linarith⟩)
      · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, hm, ?_⟩)
        push Not at h
        have hY : (Yp (-e) n k : ℝ) ≤ (-Real.log (k * ss n) + (-1) * (e/2)) / ss n := by
          have h2 := (Nat.ceil_lt_add_one (a := (-Real.log (k * ss n) + -e) / ss n) (div_nonneg (by linarith [hpos k hk]) hs.le)).le
          refine h2.trans ?_
          rw [div_add_one hs.ne']
          exact div_le_div_of_nonneg_right (by linarith) hs.le
        have h3 : (Yp (-e) n k : ℝ) < hiP k Q := by linarith
        have h4 : Yp (-e) n k < hiP k Q := by exact_mod_cast h3
        unfold hiP at h4
        omega
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hc' : (Dm n k (Yp (-e) n k) : ℝ) ≤ (W k).card + Bad (-1) (e/2) n k := by
      unfold Dm Bad; exact_mod_cast hc
    linarith
  refine (sum_le_sum h1).trans ?_
  have h2 : ((Ioc A B).biUnion W).card = ∑ k ∈ Ioc A B, (W k).card := by
    refine card_biUnion fun j _ k _ hjk => ?_
    show Disjoint (W j) (W k)
    rw [Finset.disjoint_left]
    intro Q h1 h2
    exact hjk (mex_unique Q j k (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.1)
  rw [← Nat.cast_sum, ← h2]
  refine Nat.cast_le.2 ?_
  unfold a
  refine (card_le_card (t := univ.filter (fun p : Nat.Partition n => ∃ k ∈ Finset.range (n + 1), 0 < k ∧ k ∉ p.parts ∧ (∀ j ∈ Finset.range k, 0 < j → j ∈ p.parts) ∧
      Multiset.countP (fun x => x < k) p.parts < Multiset.countP (fun x => k < x) p.parts)) ?_).trans (le_of_eq (by congr!))
  intro Q hQ
  obtain ⟨k, hk, hQk⟩ := mem_biUnion.1 hQ
  obtain ⟨hm, hlt⟩ := (mem_filter.1 hQk).2
  refine (mf _ _ _).2 ⟨k, mem_range.2 (by have := (mem_Ioc.1 hk).2; omega), hm.1, hm.2.1, fun j hj h0 => hm.2.2 j h0 (mem_range.1 hj), hlt⟩

lemma T_lim (d : ℝ) (hd : 0 < d) : (∀ᶠ n : ℕ in atTop, ⌊d * ww n⌋₊ * (⌊d * ww n⌋₊ + 1) / 2 ≤ n) ∧
    Tendsto (fun n => pp (n - ⌊d * ww n⌋₊ * (⌊d * ww n⌋₊ + 1) / 2) / pp n) atTop (𝓝 (Real.exp (-(bb * d ^ 2 / 2)))) := by
  have hk : Tendsto (fun n => ((⌊d * ww n⌋₊ + 1 : ℕ) : ℝ) / ww n) atTop (𝓝 d) := by
    have := ((tendsto_nat_floor_mul_div_atTop hd.le).comp ww_top).add ww_inv
    rw [add_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]; push_cast; rw [add_div]
  have hT := Tss le_rfl (fun n => ⌊d * ww n⌋₊ + 1) d hd hk
  simp only [Nat.add_sub_cancel] at hT
  obtain ⟨h1, h2, _⟩ := psub le_rfl _ (over_w3 le_rfl _ _ hT)
  refine ⟨h1.mono fun n h => h.le, ?_⟩
  have h3 := h2.mul hT.neg.rexp
  rw [one_mul] at h3
  refine h3.congr fun n => ?_
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma a_upper (e δ K : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hδ : 0 < δ) (hδK : δ < K) (r : ℝ)
    (hr : Ph (1/2 + Real.exp (-e)) δ - Ph (1/2 + Real.exp (-e)) K + (1 - Real.exp (-(bb * δ ^ 2 / 2))) + Real.exp (-(bb * K ^ 2 / 2)) < r) :
    ∀ᶠ n : ℕ in atTop, (a n : ℝ) / pp n < r := by
  obtain ⟨t1, t2⟩ := T_lim δ hδ
  obtain ⟨t3, t4⟩ := T_lim K (hδ.trans hδK)
  have hs := sum_lim (fun n k => (Dm n k (Yp e n k) : ℝ) + Bad 1 e n k) (1/2 + Real.exp (-e)) (by positivity) (Eup_lim e he he1) δ K hδ hδK
  have h := (hs.add (t2.const_sub 1)).add t4
  filter_upwards [h.eventually (gt_mem_nhds hr), t1, t3] with n h1 h2 h3
  refine lt_of_le_of_lt ?_ h1
  have hp := pp_pos n
  rw [div_le_iff₀ hp]
  refine (upper n e _ _ h2 h3).trans (le_of_eq ?_)
  field_simp

lemma a_lower (e δ K : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hδ : 0 < δ) (hδK : δ < K) (r : ℝ)
    (hr : r < Ph (1/2 + Real.exp e) δ - Ph (1/2 + Real.exp e) K) :
    ∀ᶠ n : ℕ in atTop, r < (a n : ℝ) / pp n := by
  have hKp : 0 < K := hδ.trans hδK
  have hs := sum_lim (fun n k => (Dm n k (Yp (-e) n k) : ℝ) - Bad (-1) (e/2) n k) (1/2 + Real.exp e) (by positivity) (Elo_lim e he he1) δ K hδ hδK
  have hsm : Tendsto (fun n => K * bb * (1 / ww n)) atTop (𝓝 (K * bb * 0)) := ww_inv.const_mul _
  rw [mul_zero] at hsm
  filter_upwards [hs.eventually (lt_mem_nhds hr), eventually_gt_atTop 0, s_tendsto.eventually (gt_mem_nhds (show 0 < e/2 by linarith)),
    hsm.eventually (gt_mem_nhds (Real.exp_pos (-e))), (T_lim K hKp).1] with n h1 hn h2 h3 h4
  have hw := ww_pos n hn
  have hp := pp_pos n
  have hss := ss_pos' n hn
  refine h1.trans_le (div_le_div_of_nonneg_right ?_ hp.le)
  refine lower n e _ _ ?_ hn he h2.le ?_
  · rcases Nat.eq_zero_or_pos ⌊K * ww n⌋₊ with h0 | h0
    · omega
    · refine le_trans ?_ h4
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      exact Nat.mul_le_mul_left _ (by omega)
  · intro k hk
    obtain ⟨k1, k2⟩ := mem_Ioc.1 hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hk3 : (k:ℝ) ≤ K * ww n := (Nat.le_floor_iff (by positivity)).1 k2
    rw [← Real.log_exp (-e)]
    refine Real.log_le_log (by positivity) (le_trans ?_ h3.le)
    calc (k:ℝ) * ss n ≤ K * ww n * ss n := mul_le_mul_of_nonneg_right hk3 hss.le
      _ = K * bb * (1 / ww n) := by rw [ss_ww]; field_simp

lemma Ph_zero (c : ℝ) : Ph c 0 = 1 / (2 * c) := by unfold Ph; simp

lemma choose_d (c η : ℝ) (hc : 0 < c) (hη : 0 < η) : ∃ δ K : ℝ, 0 < δ ∧ δ < K ∧ |Ph c δ - Ph c K - 1 / (2 * c)| < η ∧ 1 - Real.exp (-(bb * δ ^ 2 / 2)) < η ∧ Real.exp (-(bb * K ^ 2 / 2)) < η := by
  have hb := bb_pos
  have c1 : Tendsto (Ph c) (𝓝[>] 0) (𝓝 (1 / (2 * c))) := by
    rw [← Ph_zero]
    exact (Ph_deriv c hc 0).hasDerivAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have c2 : Tendsto (fun δ : ℝ => 1 - Real.exp (-(bb * δ ^ 2 / 2))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous fun δ : ℝ => 1 - Real.exp (-(bb * δ ^ 2 / 2)) := by fun_prop
    have := hcont.tendsto 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, neg_zero, Real.exp_zero, sub_self] at this
    exact this.mono_left nhdsWithin_le_nhds
  have ge : ∀ q : ℝ, 0 < q → Tendsto (fun K : ℝ => Real.exp (-(q * K ^ 2))) atTop (𝓝 0) := fun q hq =>
    Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop (by norm_num)).const_mul_atTop hq)
  have c3 : Tendsto (Ph c) atTop (𝓝 0) := by
    have := (ge (bb * c) (by positivity)).div_const (2 * c)
    rw [zero_div] at this
    exact this
  have c4 : Tendsto (fun K : ℝ => Real.exp (-(bb * K ^ 2 / 2))) atTop (𝓝 0) :=
    (ge (bb / 2) (by positivity)).congr fun K => by congr 1; ring
  obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := (((c1.eventually (Metric.ball_mem_nhds _ (show 0 < η/2 by linarith))).and (c2.eventually (gt_mem_nhds hη))).and self_mem_nhdsWithin).exists
  obtain ⟨K, ⟨k1, k2⟩, k3⟩ := (((c3.eventually (Metric.ball_mem_nhds _ (show 0 < η/2 by linarith))).and (c4.eventually (gt_mem_nhds hη))).and (eventually_gt_atTop δ)).exists
  refine ⟨δ, K, d3, k3, ?_, d2, k2⟩
  rw [Real.dist_eq] at d1 k1
  have a1 := abs_lt.1 d1
  have a2 := abs_lt.1 k1
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end QDist

open QDist Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a325434.main := by
  show Tendsto (fun n : ℕ => (OMA.S_oeis_a325434.a n : ℝ) / pp n) atTop (𝓝 (1/3 : ℝ))
  have hlim : ∀ sg : ℝ, Tendsto (fun e : ℝ => 1 / (2 * (1/2 + Real.exp (sg * e)))) (𝓝[>] 0) (𝓝 (1/3)) := by
    intro sg
    have hcont : Continuous fun e : ℝ => 1 / (2 * (1/2 + Real.exp (sg * e))) := by
      refine Continuous.div continuous_const (by fun_prop) fun e => ?_
      have := Real.exp_pos (sg * e)
      positivity
    have := hcont.tendsto 0
    rw [mul_zero, Real.exp_zero, show (1:ℝ) / (2 * (1/2 + 1)) = 1/3 by norm_num] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hone : ∀ᶠ e : ℝ in 𝓝[>] 0, e ≤ 1 := nhdsWithin_le_nhds (ge_mem_nhds one_pos)
  rw [tendsto_order]
  constructor
  · intro r hr
    obtain ⟨e, ⟨h1, h2⟩, h3⟩ := ((((hlim 1).eventually (lt_mem_nhds hr)).and hone).and self_mem_nhdsWithin).exists
    rw [one_mul] at h1
    obtain ⟨δ, K, d1, d2, d3, _, _⟩ := choose_d (1/2 + Real.exp e) (1 / (2 * (1/2 + Real.exp e)) - r) (by positivity) (by linarith)
    refine a_lower e δ K h3 h2 d1 d2 r ?_
    have := (abs_lt.1 d3).1
    linarith
  · intro r hr
    obtain ⟨e, ⟨h1, h2⟩, h3⟩ := ((((hlim (-1)).eventually (gt_mem_nhds hr)).and hone).and self_mem_nhdsWithin).exists
    rw [neg_one_mul] at h1
    obtain ⟨δ, K, d1, d2, d3, d4, d5⟩ := choose_d (1/2 + Real.exp (-e)) ((r - 1 / (2 * (1/2 + Real.exp (-e)))) / 3) (by positivity) (by linarith)
    refine a_upper e δ K h3 h2 d1 d2 r ?_
    have := (abs_lt.1 d3).2
    linarith
