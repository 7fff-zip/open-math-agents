import OMAStatements.S_oeis_a067590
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

end QDist

namespace Odi
open QDist Finset Filter MeasureTheory
open scoped Topology Real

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


open scoped Classical in
noncomputable def od (i : ℕ) : ℝ := if Odd ((Nat.digits 2 (i+1)).sum) then 1 else 0
lemma od_eq (i : ℕ) : od i = (1 - eps (i+1)) / 2 := by unfold od eps; split_ifs <;> norm_num
lemma od_bd (i : ℕ) : 0 ≤ od i ∧ od i ≤ 1 := by unfold od; split_ifs <;> norm_num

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


end Odi

namespace Odi
open QDist Finset Filter MeasureTheory
open scoped Topology Real

/-! ### parameters -/

noncomputable def S (n : ℕ) : ℝ := ss (2 * n)
noncomputable def mq (n i : ℕ) : ℝ := bm (S n * (i + 1))
noncomputable def τ (n : ℕ) : ℝ := Real.sqrt (S n ^ 3 / (2 * κ))
noncomputable def mu (n : ℕ) : ℝ := ∑ i ∈ range (2 * n), od i * (((i:ℝ) + 1) * mq n i)
noncomputable def V (n : ℕ) : ℝ := ∑ i ∈ range (2 * n), od i * (((i:ℝ) + 1) ^ 2 * br (S n * (i + 1)))
noncomputable def T3 (n : ℕ) : ℝ := ∑ i ∈ range (2 * n), od i * (((i:ℝ) + 1) ^ 3 * (mq n i * (1 + mq n i) ^ 2))

lemma good_ev : ∀ᶠ n : ℕ in atTop, 1000 ≤ n := eventually_ge_atTop 1000

/-- Thue-Morse part of a sum of a decreasing function -/
lemma od_sum (H : ℝ → ℝ) (hH : AntitoneOn H (Set.Ici 0)) (h0 : ∀ u, 0 ≤ H u) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    |2 * ∑ i ∈ range (2 * n), od i * H (s * (i + 1)) - ∑ i ∈ range (2 * n), H (s * (i + 1))| ≤ 3 * H 0 := by
  have e : 2 * ∑ i ∈ range (2 * n), od i * H (s * (i + 1)) - ∑ i ∈ range (2 * n), H (s * (i + 1)) = -∑ i ∈ range (2 * n), eps (i+1) * H (s * ((i+1:ℕ):ℝ)) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [od_eq]; push_cast; ring
  have h1 := sum_range_succ' (fun k : ℕ => eps k * H (s * k)) (2 * n)
  have h2 := sum_range_succ (fun k : ℕ => eps k * H (s * k)) (2 * n)
  rw [h2] at h1
  have h3 := tm_first H (fun u => -H u) (anti_beta H hH) s hs n
  beta_reduce at h3
  have h4 : |eps (2 * n) * H (s * ((2 * n : ℕ):ℝ))| ≤ H 0 := by
    rw [abs_mul, eps_abs, one_mul, abs_of_nonneg (h0 _)]
    exact hH (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by positivity)) (by positivity)
  rw [e, abs_neg]
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 h4
  have h5 := h0 (s * ((2 * n : ℕ):ℝ))
  simp only [eps_zero, one_mul, Nat.cast_zero, mul_zero] at h1
  rw [abs_le]
  constructor <;> linarith [a3.1, a3.2, a4.1, a4.2, h0 0]

section good
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma hn2 : 1000 ≤ 2 * n := by omega
lemma S_pos : 0 < S n := s_pos (hn2 hn)
lemma S_le : S n ≤ 1 / 20 := s_le (hn2 hn)
lemma S_sq_n : S n ^ 2 * n = κ := by
  have := s_sq_n (hn2 hn)
  push_cast at this
  unfold S; linarith

lemma mu_bd : |mu n - n| ≤ 8 / S n := by
  have hs := S_pos hn
  have h1' := QDist.mu_bd (hn2 hn)
  have h2 := od_sum h1 h1_anti (fun u => (h1_pos u).le) (S n) hs n
  have e1 : ∑ i ∈ range (2 * n), h1 (S n * (i + 1)) = S n * QDist.mu (2 * n) := by
    unfold QDist.mu QDist.mk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h1_bm _ (by positivity)]; unfold S; ring
  have e2 : ∑ i ∈ range (2 * n), od i * h1 (S n * (i + 1)) = S n * mu n := by
    unfold mu mq
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h1_bm _ (by positivity)]; ring
  rw [e1, e2, h1_zero] at h2
  have h3 : |2 * mu n - QDist.mu (2 * n)| ≤ 3 / S n := by
    rw [le_div_iff₀ hs]
    have e3 : |2 * mu n - QDist.mu (2 * n)| * S n = |2 * (S n * mu n) - S n * QDist.mu (2 * n)| := by
      rw [show 2 * (S n * mu n) - S n * QDist.mu (2 * n) = (2 * mu n - QDist.mu (2 * n)) * S n by ring, abs_mul, abs_of_pos hs]
    rw [e3]; linarith
  have h4 : |QDist.mu (2 * n) - 2 * n| ≤ 12 / S n := by
    have := h1'
    push_cast at this
    exact this
  have a3 := abs_le.1 h3
  have a4 := abs_le.1 h4
  have e8 : 8 / S n = 1 / 2 * (3 / S n + 12 / S n) + 1 / 2 * (1 / S n) := by ring
  have : 0 < 1 / S n := by positivity
  rw [abs_le]
  constructor <;> linarith [a3.1, a3.2, a4.1, a4.2]

lemma V_bd : |S n ^ 3 * V n / (2 * κ) - 1| ≤ 11 * S n := by
  have hs := S_pos hn
  have hκ := κ_pos
  have hk := κ_bd
  have h1' := QDist.V_bd (hn2 hn)
  have h2' := od_sum h2 h2_anti (fun u => (h2_pos u).le) (S n) hs n
  have e1 : ∑ i ∈ range (2 * n), h2 (S n * (i + 1)) = S n ^ 2 * QDist.V (2 * n) := by
    unfold QDist.V rk
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h2_br _ (by positivity)]; unfold S; ring
  have e2 : ∑ i ∈ range (2 * n), od i * h2 (S n * (i + 1)) = S n ^ 2 * V n := by
    unfold V
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h2_br _ (by positivity)]; ring
  have h20 : h2 0 = 1 := by unfold h2; rw [h1_zero]; simp
  rw [e1, e2, h20] at h2'
  have e : S n ^ 3 * V n / (2 * κ) - 1 = (S n ^ 3 * QDist.V (2 * n) / (4 * κ) - 1) + S n / (4 * κ) * (2 * (S n ^ 2 * V n) - S n ^ 2 * QDist.V (2 * n)) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have h5 : |S n / (4 * κ) * (2 * (S n ^ 2 * V n) - S n ^ 2 * QDist.V (2 * n))| ≤ S n := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc S n / (4 * κ) * |2 * (S n ^ 2 * V n) - S n ^ 2 * QDist.V (2 * n)| ≤ S n / (4 * κ) * (3 * 1) := mul_le_mul_of_nonneg_left h2' (by positivity)
      _ ≤ S n := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h6 : |S n ^ 3 * QDist.V (2 * n) / (4 * κ) - 1| ≤ 10 * S n := h1'
  linarith

omit hn in
lemma mq_nonneg (n i : ℕ) : 0 ≤ mq n i := mk_nonneg (2 * n) i

lemma T3_nonneg : 0 ≤ T3 n := sum_nonneg fun i _ => by
  have := mq_nonneg n i
  have := (od_bd i).1
  positivity

lemma T3_bd : S n ^ 4 * T3 n ≤ 1600 := by
  have hs := S_pos hn
  have h := QDist.T3_bd (hn2 hn)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  unfold T3 QDist.T3
  refine sum_le_sum fun i _ => ?_
  have := mq_nonneg n i
  exact mul_le_of_le_one_left (by positivity) (od_bd i).2

lemma tau_sq : τ n ^ 2 = S n ^ 3 / (2 * κ) := Real.sq_sqrt (div_nonneg (pow_nonneg (S_pos hn).le 3) (by linarith [κ_pos]))
lemma tau_pos : 0 < τ n := Real.sqrt_pos.2 (div_pos (pow_pos (S_pos hn) 3) (by linarith [κ_pos]))

lemma mu_tau : ((mu n - n) * τ n) ^ 2 ≤ 100 * S n := by
  have hs := S_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h2 : (mu n - n) ^ 2 ≤ (8 / S n) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mu_bd hn) 2
  rw [mul_pow, tau_sq hn]
  calc (mu n - n) ^ 2 * (S n ^ 3 / (2 * κ)) ≤ (8 / S n) ^ 2 * (S n ^ 3 / (2 * κ)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 32 * S n / κ := by field_simp; norm_num
    _ ≤ 100 * S n := by rw [div_le_iff₀ hκ]; nlinarith

lemma T3_tau : (T3 n * τ n ^ 3) ^ 2 ≤ 10 ^ 8 * S n := by
  have hs := S_pos hn
  have hk := κ_bd
  have hκ := κ_pos
  have h1 : T3 n ≤ 1600 / S n ^ 4 := by
    rw [le_div_iff₀ (by positivity)]; linarith [T3_bd hn]
  have h2 : T3 n ^ 2 ≤ (1600 / S n ^ 4) ^ 2 := pow_le_pow_left₀ (T3_nonneg hn) h1 2
  have hκ3 : (1:ℝ)/2 ≤ κ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 82/100) hk.1 3
    norm_num at this ⊢; linarith
  calc (T3 n * τ n ^ 3) ^ 2 = T3 n ^ 2 * (τ n ^ 2) ^ 3 := by ring
    _ ≤ (1600 / S n ^ 4) ^ 2 * (S n ^ 3 / (2 * κ)) ^ 3 := by rw [tau_sq hn]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 320000 * S n / κ ^ 3 := by field_simp; norm_num
    _ ≤ 10 ^ 8 * S n := by rw [div_le_iff₀ (by positivity)]; nlinarith

end good

lemma two_top : Tendsto (fun n : ℕ => 2 * n) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
lemma S_tendsto : Tendsto S atTop (𝓝 0) := s_tendsto.comp two_top

lemma of_sq_le (f : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, f n ^ 2 ≤ C * S n) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.sqrt (C * S n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (S_tendsto.const_mul C)
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h] with n hn
  exact Real.abs_le_sqrt hn

lemma Vtau_lim : Tendsto (fun n => V n * τ n ^ 2) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := S_tendsto.const_mul 11
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [good_ev] with n hn
  rw [tau_sq hn, Real.norm_eq_abs, show V n * (S n ^ 3 / (2 * κ)) = S n ^ 3 * V n / (2 * κ) by ring]
  exact V_bd hn

/-! ### the characteristic function -/

open scoped Classical in
noncomputable def ff (n i : ℕ) (θ : ℝ) : ℂ := if Odd ((Nat.digits 2 (i+1)).sum) then Ge (mq n i) (((i:ℝ) + 1) * θ) else 1
noncomputable def Φ (n : ℕ) (θ : ℝ) : ℂ := ∏ i ∈ range (2 * n), ff n i θ
noncomputable def Ψ (n : ℕ) (t : ℝ) : ℂ := Φ n (τ n * t) * Complex.exp (-(Complex.I * (n * (τ n * t) : ℝ)))

lemma ff_cont (n i : ℕ) : Continuous (ff n i) := by
  unfold ff
  split_ifs
  · exact (Ge_cont _ (mq_nonneg n i)).comp (by fun_prop)
  · fun_prop
lemma Φ_cont (n : ℕ) : Continuous (Φ n) := by unfold Φ; exact continuous_finsetProd _ fun i _ => ff_cont n i
lemma Ψ_cont (n : ℕ) : Continuous (Ψ n) := by unfold Ψ; have := Φ_cont n; fun_prop

lemma ff_factor (n i : ℕ) (x θ : ℝ) (hx : x = ((i:ℝ) + 1) * θ) : ‖ff n i θ * Complex.exp (-(Complex.I * (od i * (mq n i * x) : ℝ))) -
      ((Real.exp (-(od i * (mq n i * (1 + mq n i)) * x ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ 40 * (od i * (mq n i * (1 + mq n i) ^ 2) * |x| ^ 3) := by
  subst hx
  unfold ff od
  by_cases h : Odd ((Nat.digits 2 (i+1)).sum)
  · simp only [h, if_true, one_mul]
    exact Ge_factor (mq n i) (mq_nonneg n i) _
  · simp only [h, if_false, zero_mul, zero_div, neg_zero, Real.exp_zero]
    simp

lemma Ge_decay' (m x v : ℝ) (hm : 0 ≤ m) (hv0 : 0 ≤ v) (hv : v ≤ m * (1 + m)) (h1 : v ≤ 1) :
    ‖Ge m x‖ ≤ Real.exp (-(v / 5 * (1 - Real.cos x))) := by
  set t := 1 - Real.cos x with ht
  have t0 : 0 ≤ t := sub_nonneg.2 (Real.cos_le_one x)
  have t2 : t ≤ 2 := by have := Real.neg_one_le_cos x; linarith
  have hsq := De_sq m x
  rw [← ht] at hsq
  set D := ‖1 - (m:ℂ) * (Complex.exp (Complex.I * x) - 1)‖ with hD
  have hD1 : 1 ≤ D := De_ge m x hm
  have hy : 2 * v * t ≤ 4 := by nlinarith
  have hy0 : 0 ≤ 2 * v * t := by positivity
  have hexp : Real.exp (2 * (v * t / 5)) ≤ 1 + 2 * v * t := by
    have hl : 2 * (v * t / 5) ≤ Real.log (1 + 2 * v * t) := by
      have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + 2 * v * t by linarith)
      refine le_trans ?_ this
      rw [le_sub_iff_add_le, inv_eq_one_div, ← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
      nlinarith
    calc Real.exp (2 * (v * t / 5)) ≤ Real.exp (Real.log (1 + 2 * v * t)) := Real.exp_le_exp.2 hl
      _ = _ := Real.exp_log (by linarith)
  have hE : Real.exp (v * t / 5) ≤ D := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [hsq, ← Real.exp_nat_mul]
    have := mul_le_mul_of_nonneg_right hv t0
    push_cast; linarith
  unfold Ge
  rw [norm_inv, ← hD, Real.exp_neg]
  refine inv_anti₀ (Real.exp_pos _) (le_trans (Real.exp_le_exp.2 ?_) hE)
  linarith

lemma ff_norm (n i : ℕ) (θ c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc : c ≤ br (S n * (i + 1))) : ‖ff n i θ‖ ≤ Real.exp (-(c / 5 * (od i * (1 - Real.cos (((i:ℝ) + 1) * θ))))) := by
  unfold ff od
  by_cases h : Odd ((Nat.digits 2 (i+1)).sum)
  · simp only [h, if_true, one_mul]
    exact Ge_decay' _ _ _ (mq_nonneg n i) h0 hc h1
  · simp only [h, if_false, zero_mul, mul_zero, neg_zero, Real.exp_zero]
    simp

lemma ff_le (n i : ℕ) (θ : ℝ) : ‖ff n i θ‖ ≤ 1 := by
  unfold ff
  split_ifs
  · exact Ge_le _ _ (mq_nonneg n i)
  · simp

lemma clt (t : ℝ) : Tendsto (fun n => Ψ n t) atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
  set A : ℕ → ℂ := fun n => ∏ i ∈ range (2 * n), (ff n i (τ n * t) *
      Complex.exp (-(Complex.I * (od i * (mq n i * (((i:ℝ) + 1) * (τ n * t))) : ℝ)))) with hA
  set Bb : ℕ → ℂ := fun n => ∏ i ∈ range (2 * n), ((Real.exp (-(od i * (mq n i * (1 + mq n i)) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ) with hB
  have hBe : ∀ n, Bb n = ((Real.exp (-(V n * τ n ^ 2 * (t ^ 2 / 2))) : ℝ) : ℂ) := by
    intro n
    simp only [hB]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, sum_neg_distrib]
    congr 3
    unfold V
    rw [sum_mul, sum_mul]
    exact sum_congr rfl fun i _ => by unfold br mq; ring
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
    refine (prod_diff (2 * n) _ _ (fun i => ?_) (fun i => ?_)).trans ?_
    · rw [norm_mul]
      have e1 : ‖Complex.exp (-(Complex.I * (od i * (mq n i * (((i:ℝ) + 1) * (τ n * t))) : ℝ)))‖ = 1 := by
        rw [← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
      rw [e1, mul_one]
      exact ff_le _ _ _
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have hm := mq_nonneg n i
      have ho := (od_bd i).1
      have : 0 ≤ od i * (mq n i * (1 + mq n i)) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2 := by positivity
      linarith
    · have hterm : ∀ i ∈ range (2 * n), ‖ff n i (τ n * t) *
          Complex.exp (-(Complex.I * (od i * (mq n i * (((i:ℝ) + 1) * (τ n * t))) : ℝ))) -
          ((Real.exp (-(od i * (mq n i * (1 + mq n i)) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
          40 * |t| ^ 3 * (od i * (((i:ℝ) + 1) ^ 3 * (mq n i * (1 + mq n i) ^ 2)) * τ n ^ 3) := by
        intro i _
        refine (ff_factor n i _ _ rfl).trans (le_of_eq ?_)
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
  have : ∑ i ∈ range (2 * n), od i * (mq n i * (((i:ℝ) + 1) * (τ n * t))) = mu n * (τ n * t) := by
    unfold mu; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [this]; push_cast; ring

/-! ### decay -/

lemma br_ge (u : ℝ) (hu : 0 < u) : Real.exp (-u) ≤ br u := by
  have h0 := em_pos u hu
  have e : br u = Real.exp u / (Real.exp u - 1) ^ 2 := by unfold br bm; field_simp; ring
  rw [e, le_div_iff₀ (by positivity), Real.exp_neg]
  have hx := Real.exp_pos u
  have h1 : 1 < Real.exp u := by linarith
  rw [inv_mul_le_iff₀ hx]
  nlinarith

lemma Φ_bound (n M : ℕ) (hM : M ≤ 2 * n) (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (hc : ∀ i < M, c ≤ br (S n * (i + 1))) (θ : ℝ) :
    ‖Φ n θ‖ ≤ Real.exp (-(c / 5 * ∑ i ∈ range M, od i * (1 - Real.cos (((i:ℝ) + 1) * θ)))) := by
  unfold Φ
  rw [norm_prod]
  have hb : ∏ i ∈ range (2 * n), ‖ff n i θ‖ ≤ ∏ i ∈ range M, ‖ff n i θ‖ := by
    rw [← prod_range_mul_prod_Ico _ hM]
    exact mul_le_of_le_one_right (prod_nonneg fun _ _ => norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ff_le n i θ)
  refine hb.trans ?_
  refine (prod_le_prod (fun _ _ => norm_nonneg _) fun i hi => ff_norm n i θ c h0 h1 (hc i (mem_range.1 hi))).trans ?_
  rw [← Real.exp_sum, sum_neg_distrib, ← mul_sum]

noncomputable def Qq (n : ℕ) : ℕ := Nat.log 2 ⌊1 / S n⌋₊

section good2
variable {n : ℕ} (hn : 1000 ≤ n)
include hn

lemma Q_bd : (2:ℝ) ^ Qq n * S n ≤ 1 ∧ 1 < 2 ^ (Qq n + 1) * S n ∧ 3 ≤ Qq n := by
  have hs := S_pos hn
  have hsl := S_le hn
  have h15 : 15 ≤ 1 / S n := by rw [le_div_iff₀ hs]; linarith
  have hf : 15 ≤ ⌊1 / S n⌋₊ := Nat.le_floor (by push_cast; linarith)
  have h1 : 2 ^ Qq n ≤ ⌊1 / S n⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have h2 : ⌊1 / S n⌋₊ < 2 ^ (Qq n + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  refine ⟨?_, ?_, ?_⟩
  · have : (2:ℝ) ^ Qq n ≤ 1 / S n := le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
    rwa [le_div_iff₀ hs] at this
  · have : 1 / S n < 2 ^ (Qq n + 1) := by
      have := Nat.lt_floor_add_one (1 / S n)
      have h3 : ((⌊1 / S n⌋₊ + 1 : ℕ):ℝ) ≤ ((2 ^ (Qq n + 1) : ℕ):ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    rwa [div_lt_iff₀ hs] at this
  · exact Nat.le_log_of_pow_le (by norm_num) (by omega)

lemma N_big : 8 / S n ≤ 2 * n := by
  have hs := S_pos hn
  have h1 := S_sq_n hn
  have hk := κ_bd
  have hsl := S_le hn
  rw [div_le_iff₀ hs]
  have : 8 * S n ≤ 2 * n * S n * S n := by nlinarith
  nlinarith

lemma nearB (θ : ℝ) (hθ : |θ| ≤ 3 * S n) : ‖Φ n θ‖ ≤ Real.exp (-(1/20000 * (θ / τ n) ^ 2)) := by
  have hs := S_pos hn
  have hκ := κ_pos
  have hk := κ_bd
  obtain ⟨q1, q2, q3⟩ := Q_bd hn
  have hbig := N_big hn
  have h2Q : (2:ℝ) ^ Qq n ≤ 1 / S n := by rw [le_div_iff₀ hs]; exact q1
  have hMN : 2 ^ Qq n - 1 ≤ 2 * n := by
    have : ((2 ^ Qq n : ℕ):ℝ) ≤ ((2 * n : ℕ):ℝ) := by
      push_cast
      have : 1 / S n ≤ 8 / S n := div_le_div_of_nonneg_right (by norm_num) hs.le
      linarith
    have : 2 ^ Qq n ≤ 2 * n := by exact_mod_cast this
    omega
  have hk1 : ∀ i : ℕ, i < 2 ^ Qq n - 1 → S n * ((i:ℝ) + 1) ≤ 1 := by
    intro i hi
    have : ((i + 1 : ℕ):ℝ) ≤ ((2 ^ Qq n : ℕ):ℝ) := by exact_mod_cast (by omega : i + 1 ≤ 2 ^ Qq n)
    push_cast at this
    nlinarith
  have h := Φ_bound n (2 ^ Qq n - 1) hMN (1/3) (by norm_num) (by norm_num) (fun i hi => by
    refine le_trans ?_ (br_ge _ (by positivity))
    have h3 := hk1 i hi
    have h4 : Real.exp (-1) ≤ Real.exp (-(S n * (i + 1))) := Real.exp_le_exp.2 (by linarith)
    have h5 := Real.exp_neg_one_gt_d9
    linarith) θ
  refine h.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  have hlow : θ ^ 2 / 5 * ∑ i ∈ range (2 ^ Qq n - 1), od i * ((i:ℝ) + 1) ^ 2 ≤ ∑ i ∈ range (2 ^ Qq n - 1), od i * (1 - Real.cos (((i:ℝ) + 1) * θ)) := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hx : |((i:ℝ) + 1) * θ| ≤ π := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
      have := hk1 i (mem_range.1 hi)
      have h3 : ((i:ℝ) + 1) * |θ| ≤ ((i:ℝ) + 1) * (3 * S n) := mul_le_mul_of_nonneg_left hθ (by positivity)
      nlinarith [Real.pi_gt_three]
    have h1 := mul_le_mul_of_nonneg_left (QDist.one_sub_cos _ hx) (od_bd i).1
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
  have hM : 1 / (4 * S n) ≤ (2:ℝ) ^ (Qq n - 1) := by
    rw [div_le_iff₀ (by positivity)]
    have e : (2:ℝ) ^ (Qq n + 1) = 4 * 2 ^ (Qq n - 1) := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [e] at q2; linarith
  have hM3 : (1 / (4 * S n)) ^ 3 ≤ ((2:ℝ) ^ (Qq n - 1)) ^ 3 := pow_le_pow_left₀ (by positivity) hM 3
  have e : (θ / τ n) ^ 2 = 2 * κ * θ ^ 2 / S n ^ 3 := by rw [div_pow, tau_sq hn]; field_simp
  have hfin : 1/20000 * (2 * κ * θ ^ 2 / S n ^ 3) ≤ 1/3/5 * (θ ^ 2 / 5 * (1/2 * (1 / (4 * S n)) ^ 3)) := by
    have e1 : 1/3/5 * (θ ^ 2 / 5 * (1/2 * (1 / (4 * S n)) ^ 3)) = 1/9600 * (θ ^ 2 / S n ^ 3) := by field_simp; ring
    have e2 : 1/20000 * (2 * κ * θ ^ 2 / S n ^ 3) = κ/10000 * (θ ^ 2 / S n ^ 3) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [e]
  refine hfin.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlow
  linarith

lemma farB' (θ : ℝ) (h0 : 3 * S n ≤ θ) (hpi : θ ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (100000 * S n))) := by
  have hs := S_pos hn
  have hθ : 0 < θ := by linarith
  obtain ⟨q1, q2, q3⟩ := Q_bd hn
  have hbig := N_big hn
  obtain ⟨R, hR⟩ : ∃ R, Qq n + 3 = R + 4 := ⟨Qq n - 1, by omega⟩
  have e8 : (2:ℝ) ^ (R+4) = 8 * 2 ^ Qq n := by rw [← hR, pow_add]; ring
  have hup : (2:ℝ) ^ (R+4) * S n ≤ 8 := by rw [e8]; linarith
  have hlo : 4 < (2:ℝ) ^ (R+4) * S n := by rw [e8]; rw [pow_succ] at q2; linarith
  have hMN : 2 ^ (R+4) - 1 ≤ 2 * n := by
    have h1 : (2:ℝ) ^ (R+4) ≤ 8 / S n := by rw [le_div_iff₀ hs]; exact hup
    have : ((2 ^ (R+4) : ℕ):ℝ) ≤ ((2 * n : ℕ):ℝ) := by push_cast; linarith
    have : 2 ^ (R+4) ≤ 2 * n := by exact_mod_cast this
    omega
  have h := Φ_bound n (2 ^ (R+4) - 1) hMN (1/3000) (by norm_num) (by norm_num) (fun i hi => by
    refine le_trans ?_ (br_ge _ (by positivity))
    have h3 : S n * ((i:ℝ) + 1) ≤ 8 := by
      have : ((i + 1 : ℕ):ℝ) ≤ ((2 ^ (R+4) : ℕ):ℝ) := by exact_mod_cast (by omega : i + 1 ≤ 2 ^ (R+4))
      push_cast at this
      nlinarith
    have h4 : Real.exp (-8) ≤ Real.exp (-(S n * (i + 1))) := Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp 8 ≤ 3000 := by
      have e1 := Real.exp_one_lt_d9
      have : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le e1.le 8).trans (by norm_num)
    have h6 : 1/3000 ≤ Real.exp (-8) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 8) h5
    linarith) θ
  refine h.trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  rw [od_shift (2 ^ (R+4)) (by positivity) (fun x => 1 - Real.cos (x * θ))]
  have hfar := far_sum R θ hθ hpi (by
    rw [div_le_iff₀ hθ]
    have := Real.pi_lt_d2
    have hp : (0:ℝ) < 2 ^ (R+4) := by positivity
    have : 3/10 * (2:ℝ) ^ (R+4) * (3 * S n) ≤ 3/10 * 2 ^ (R+4) * θ := mul_le_mul_of_nonneg_left h0 (by positivity)
    nlinarith)
  have h4 : 4 / S n ≤ (2:ℝ) ^ (R+4) := by rw [div_le_iff₀ hs]; exact hlo.le
  have e : 1 / (100000 * S n) ≤ 1/3000/5 * (1/20 * (4 / S n)) := by
    have : 1/3000/5 * (1/20 * (4 / S n)) = 4/300000 * (1 / S n) := by ring
    have e2 : 1 / (100000 * S n) = 1/100000 * (1 / S n) := by field_simp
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
    · rw [mul_neg, Ge_conj]
    · rw [map_one]
  rw [this, Complex.norm_conj]

lemma farB (θ : ℝ) (h0 : 3 * S n ≤ |θ|) (hpi : |θ| ≤ π) : ‖Φ n θ‖ ≤ Real.exp (-(1 / (100000 * S n))) := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at h0 hpi; exact farB' hn θ h0 hpi
  · rw [abs_of_nonpos h] at h0 hpi
    rw [← Φ_neg]; exact farB' hn (-θ) h0 hpi

omit hn in
lemma Ψ_norm (n : ℕ) (t : ℝ) : ‖Ψ n t‖ = ‖Φ n (τ n * t)‖ := by
  unfold Ψ
  rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]

end good2

lemma inv_s_top : Tendsto (fun n => 1 / S n) atTop atTop := by
  have h2 : Tendsto S atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨S_tendsto, good_ev.mono fun n hn => S_pos hn⟩
  have := tendsto_inv_nhdsGT_zero.comp h2
  exact this.congr fun n => by simp [one_div]

lemma far_small : ∀ᶠ n : ℕ in atTop, (1 + (π / τ n) ^ 2) * Real.exp (-(1 / (100000 * S n))) ≤ 1 := by
  have hx : Tendsto (fun n : ℕ => 1 / S n / 100000) atTop atTop := inv_s_top.atTop_div_const (by norm_num)
  have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hx).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (50 * 100000 ^ 3) by positivity))
  filter_upwards [good_ev, h3] with n hn a2
  have hs := S_pos hn
  have hsl := S_le hn
  have hκ := κ_bd
  have hκ0 := κ_pos
  simp only [Function.comp] at a2
  have e0 : 1 / S n / 100000 = 1 / (100000 * S n) := by field_simp
  rw [e0] at a2
  set E := Real.exp (-(1 / (100000 * S n))) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have e1 : (1 / (100000 * S n)) ^ 3 * E = E / S n ^ 3 / 100000 ^ 3 := by field_simp
  rw [e1, div_lt_div_iff₀ (by positivity) (by positivity)] at a2
  have c5 : 1 + (π / τ n) ^ 2 ≤ 50 / S n ^ 3 := by
    rw [div_pow, tau_sq hn, div_div_eq_mul_div, le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    have hp : π ^ 2 ≤ 10 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have : S n ^ 3 ≤ 1 := pow_le_one₀ hs.le (by linarith)
    nlinarith
  calc (1 + (π / τ n) ^ 2) * E ≤ 50 / S n ^ 3 * E := mul_le_mul_of_nonneg_right c5 hE0.le
    _ = 50 * (E / S n ^ 3) := by ring
    _ ≤ 1 := by
        have : E / S n ^ 3 * (50 * 100000 ^ 3) < 1 * 100000 ^ 3 := by linarith
        linarith

noncomputable def Kk (n : ℕ) (t : ℝ) : ℂ := Set.indicator (Set.Ioc (-(π / τ n)) (π / τ n)) (Ψ n) t

lemma tau_tendsto : Tendsto (fun n => π / τ n) atTop atTop := by
  have hp := Real.pi_pos
  have h1 : Tendsto τ atTop (𝓝 0) := by
    refine of_sq_le _ 2 ?_
    filter_upwards [good_ev] with n hn
    have hs := S_pos hn
    have h6 := S_le hn
    have hk := κ_bd
    rw [tau_sq hn, div_le_iff₀ (by linarith [κ_pos])]
    have : S n ^ 2 ≤ 1 := by nlinarith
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

lemma Kk_bound : ∀ᶠ n : ℕ in atTop, ∀ t, ‖Kk n t‖ ≤ Real.exp (-(1/20000) * t ^ 2) + (1 + t ^ 2)⁻¹ := by
  filter_upwards [good_ev, far_small] with n hn hf t
  have hτ := tau_pos hn
  have hs := S_pos hn
  unfold Kk
  by_cases ht : t ∈ Set.Ioc (-(π / τ n)) (π / τ n)
  · rw [Set.indicator_of_mem ht, Ψ_norm]
    have ht' : |t| ≤ π / τ n := abs_le.2 ⟨ht.1.le, ht.2⟩
    by_cases hc : |τ n * t| ≤ 3 * S n
    · have h := nearB hn _ hc
      rw [mul_div_cancel_left₀ _ hτ.ne'] at h
      rw [neg_mul]
      have : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      linarith
    · have hpi : |τ n * t| ≤ π := by
        rw [abs_mul, abs_of_pos hτ]
        rwa [le_div_iff₀ hτ, mul_comm] at ht'
      have h := farB hn _ (not_le.1 hc).le hpi
      have h2 : Real.exp (-(1 / (100000 * S n))) ≤ (1 + t ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        have : t ^ 2 ≤ (π / τ n) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
        have := Real.exp_pos (-(1 / (100000 * S n)))
        nlinarith
      have := Real.exp_pos (-(1/20000) * t ^ 2)
      linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

lemma Kk_int : Tendsto (fun n => ∫ t, Kk n t) atTop (𝓝 ((Real.sqrt (2 * π) : ℝ) : ℂ)) := by
  have hlim : ∫ t : ℝ, Real.exp (-(1/2) * t ^ 2) = Real.sqrt (2 * π) := by
    rw [integral_gaussian]; congr 1; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(1/20000) * t ^ 2) + (1 + t ^ 2)⁻¹) ?_ ?_ ?_
    (Eventually.of_forall Kk_lim)
  · refine Eventually.of_forall fun n => ?_
    unfold Kk
    exact (Ψ_cont n).aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Kk_bound.mono fun n h => Eventually.of_forall h
  · exact (integrable_exp_neg_mul_sq (by norm_num)).add integrable_inv_one_add_sq

end Odi

namespace Odi
open QDist Finset Filter MeasureTheory
open scoped Topology Real
open OMA.S_oeis_a067590

/-! ### coefficients -/

open scoped Classical in
noncomputable def yo (i : ℕ) : PowerSeries ℝ := if Odd ((Nat.digits 2 (i+1)).sum) then Yk (i+1) else 1

open scoped Classical in
open scoped PowerSeries.WithPiTopology in
lemma card_coeff (n : ℕ) : (count n : ℝ) = PowerSeries.coeff n (∏ i ∈ range (2 * n), yo i) := by
  have h := Nat.Partition.hasProd_powerSeriesMk_card_restricted ℝ (fun i => i ≤ 2 * n ∧ Odd ((Nat.digits 2 i).sum))
  have h2 : HasProd (fun i : ℕ => if i + 1 ≤ 2 * n ∧ Odd ((Nat.digits 2 (i+1)).sum) then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (∏ i ∈ range (2 * n), yo i) := by
    have h3 := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional ℕ) (f := fun i : ℕ => if i + 1 ≤ 2 * n ∧ Odd ((Nat.digits 2 (i+1)).sum) then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1)
      (s := range (2 * n)) (fun i hi => if_neg (by simp at hi; omega))
    have h3e : ∏ i ∈ range (2 * n), (if i + 1 ≤ 2 * n ∧ Odd ((Nat.digits 2 (i+1)).sum) then ∑' j : ℕ, (PowerSeries.X : PowerSeries ℝ) ^ ((i + 1) * j) else 1) = ∏ i ∈ range (2 * n), yo i := ?_
    · rw [← h3e]; exact h3
    refine prod_congr rfl fun i hi => ?_
    have hi' : i + 1 ≤ 2 * n := by have := mem_range.1 hi; omega
    unfold yo
    by_cases ho : Odd ((Nat.digits 2 (i+1)).sum)
    · rw [if_pos ⟨hi', ho⟩, if_pos ho]
      have hc : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) = 0 := by simp
      have h4 := PowerSeries.WithPiTopology.one_sub_mul_tsum_pow_of_constantCoeff_eq_zero hc
      simp only [← pow_mul] at h4
      have h5 := Yk_mul (i + 1) (Nat.succ_pos i)
      have hne : (1 - (PowerSeries.X : PowerSeries ℝ) ^ (i + 1)) ≠ 0 := fun h0 => by rw [h0, zero_mul] at h5; exact zero_ne_one h5
      exact mul_left_cancel₀ hne (h4.trans h5.symm)
    · rw [if_neg (fun h => ho h.2), if_neg ho]
  have h6 := h.unique h2
  rw [← h6, PowerSeries.coeff_mk]
  unfold count
  congr 2
  unfold Nat.Partition.restricted
  ext p
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hp i hi
    refine ⟨?_, hp i hi⟩
    have : i ≤ n := by rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hi
    omega
  · intro hp i hi
    exact (hp i hi).2

lemma Ev_prod (N : ℕ) (z : ℂ) (hz : ‖z‖ < 1) :
    Ev (∏ i ∈ range N, yo i) z (∏ i ∈ range N, open scoped Classical in if Odd ((Nat.digits 2 (i+1)).sum) then (1 - z ^ (i + 1))⁻¹ else 1) := by
  classical
  induction N with
  | zero => simpa using Ev_one z
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ]
    refine Ev_mul _ _ _ _ _ ih ?_
    unfold yo
    by_cases ho : Odd ((Nat.digits 2 (N+1)).sum)
    · rw [if_pos ho, if_pos ho]; exact Ev_Y (N+1) (Nat.succ_pos N) z hz
    · rw [if_neg ho, if_neg ho]; exact Ev_one z

open scoped Classical in
noncomputable def Zod (n : ℕ) : ℝ := ∏ i ∈ range (2 * n), if Odd ((Nat.digits 2 (i+1)).sum) then (1 - Real.exp (-(S n * (i + 1))))⁻¹ else 1

open scoped Classical in
lemma prod_val {n : ℕ} (hn : 1000 ≤ n) (θ : ℝ) : (∏ i ∈ range (2 * n), if Odd ((Nat.digits 2 (i+1)).sum) then (1 - Complex.exp (-(S n) + Complex.I * θ) ^ (i + 1))⁻¹ else 1) =
    ((Zod n : ℝ) : ℂ) * Φ n θ := by
  have hs := S_pos hn
  unfold Zod Φ
  rw [Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  unfold ff
  by_cases ho : Odd ((Nat.digits 2 (i+1)).sum)
  · rw [if_pos ho, if_pos ho, if_pos ho]
    obtain ⟨t1, t2⟩ := term_mem (S n) hs i
    set q := Real.exp (-(S n * (i + 1))) with hq
    have hq0 : 0 < q := Real.exp_pos _
    have hm : mq n i = q / (1 - q) := by
      unfold mq bm
      have : Real.exp (S n * (i + 1)) = q⁻¹ := by rw [hq, ← Real.exp_neg, neg_neg]
      rw [this]; field_simp
    have hz : Complex.exp (-(S n) + Complex.I * θ) ^ (i + 1) = (q : ℂ) * Complex.exp (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) := by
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
  · rw [if_neg ho, if_neg ho, if_neg ho]; simp

lemma main_id {n : ℕ} (hn : 1000 ≤ n) : 2 * π * ((count n : ℂ) * (Real.exp (-(S n * n)) : ℝ)) =
    ((Zod n * τ n : ℝ) : ℂ) * ∫ t, Kk n t := by
  classical
  have hτ := tau_pos hn
  have hp := Real.pi_pos
  have hs := S_pos hn
  set A := ∏ i ∈ range (2 * n), yo i with hA
  set ρ := Real.exp (-S n) with hρ
  have hρ1 : ρ < 1 := by rw [hρ, Real.exp_lt_one_iff]; linarith
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hzn : ∀ θ : ℝ, ‖Complex.exp (-(S n) + Complex.I * θ)‖ = ρ := by
    intro θ; rw [Complex.norm_exp, hρ]; congr 1; simp
  have hsum0 : Summable fun j => |PowerSeries.coeff j A| * ρ ^ j := by
    have := (Ev_prod (2 * n) (Complex.exp (-(S n) + Complex.I * (0:ℝ))) (by rw [hzn]; exact hρ1)).1
    refine this.congr fun j => ?_
    rw [norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs]
  have hint : HasSum (fun j : ℕ => ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(S n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))))
      (∫ θ in (-π)..π, (((Zod n : ℝ) : ℂ) * Φ n θ) * Complex.exp (-(Complex.I * (n * θ : ℝ)))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun j _ => |PowerSeries.coeff j A| * ρ ^ j) ?_ ?_ ?_ ?_ ?_
    · intro j
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · intro j
      refine Eventually.of_forall fun θ _ => ?_
      rw [norm_mul, norm_mul, norm_pow, hzn, Complex.norm_real, Real.norm_eq_abs, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]
    · exact Eventually.of_forall fun θ _ => hsum0
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      have h := (Ev_prod (2 * n) (Complex.exp (-(S n) + Complex.I * θ)) (by rw [hzn]; exact hρ1)).2
      rw [prod_val hn] at h
      exact h.mul_right _
  have hterm : ∀ j : ℕ, ∫ θ in (-π)..π, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(S n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))) =
      if j = n then 2 * π * ((count n : ℂ) * (Real.exp (-(S n * n)) : ℝ)) else 0 := by
    intro j
    have e : ∀ θ : ℝ, ((PowerSeries.coeff j A : ℝ) : ℂ) * Complex.exp (-(S n) + Complex.I * θ) ^ j * Complex.exp (-(Complex.I * (n * θ : ℝ))) =
        (((PowerSeries.coeff j A : ℝ) : ℂ) * (Real.exp (-(S n * j)) : ℝ)) * Complex.exp (Complex.I * (((j:ℤ) - (n:ℤ) : ℤ) : ℂ) * θ) := by
      intro θ
      rw [← Complex.exp_nat_mul, Complex.ofReal_exp, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, int_exp]
    by_cases h : j = n
    · subst h
      rw [if_pos rfl, if_pos (by simp), hA, ← card_coeff]; push_cast; ring
    · rw [if_neg h, if_neg (by omega), mul_zero]
  simp only [hterm] at hint
  have h1 := hint.unique (hasSum_ite_eq n _)
  rw [← h1]
  simp only [mul_assoc]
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

lemma main_re {n : ℕ} (hn : 1000 ≤ n) : 2 * π * (count n * Real.exp (-(S n * n))) = Zod n * τ n * (∫ t, Kk n t).re := by
  have h := congrArg Complex.re (main_id hn)
  rw [Complex.re_ofReal_mul] at h
  rw [← h]
  have : (2 * (π:ℂ) * ((count n : ℂ) * (Real.exp (-(S n * n)) : ℝ))) = ((2 * π * (count n * Real.exp (-(S n * n))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

/-! ### the normalisation -/

noncomputable def GG (u : ℝ) : ℝ := -Real.log (1 - Real.exp (-u))
noncomputable def Ee (n : ℕ) : ℝ := ∑ i ∈ range (2 * n), eps (i+1) * GG (S n * (i + 1))

lemma Zod_sq {n : ℕ} (hn : 1000 ≤ n) : Zod n ^ 2 * Real.exp (Ee n) = (Pf (2 * n) (S n))⁻¹ := by
  classical
  have hs := S_pos hn
  unfold Zod Ee Pf
  rw [Real.exp_sum, ← prod_pow, ← prod_mul_distrib, ← prod_inv_distrib]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨t1, t2⟩ := term_mem (S n) hs i
  unfold GG eps
  by_cases ho : Odd ((Nat.digits 2 (i+1)).sum)
  · rw [if_pos ho, if_pos ho, neg_mul_neg, one_mul, Real.exp_log t1]; field_simp
  · rw [if_neg ho, if_neg ho, one_mul, Real.exp_neg, Real.exp_log t1]; simp

/-- `K u = log (u / (1 - e^{-u}))` -/
noncomputable def Ku (u : ℝ) : ℝ := u + Real.log (h1 u)

lemma Ku_zero : Ku 0 = 0 := by unfold Ku; rw [h1_zero]; simp
lemma Ku_cont : Continuous Ku := by
  unfold Ku
  exact continuous_id.add (Continuous.log h1_cont fun u => (h1_pos u).ne')
lemma Ku_eq (u : ℝ) (hu : 0 < u) : GG u = Ku u - Real.log u := by
  have h0 := em_pos u hu
  have hx := Real.exp_pos u
  unfold GG Ku
  rw [h1_bm u hu, Real.log_mul hu.ne' (bm_pos u hu).ne']
  have : 1 - Real.exp (-u) = Real.exp (-u) * (Real.exp u - 1) := by
    rw [mul_sub, ← Real.exp_add]; simp
  rw [this, Real.log_mul (Real.exp_pos _).ne' h0.ne', Real.log_exp]
  unfold bm
  rw [one_div, Real.log_inv]; ring

noncomputable def wu (u : ℝ) : ℝ := 1 / u - bm u

lemma Ku_deriv (u : ℝ) (hu : 0 < u) : HasDerivAt Ku (wu u) u := by
  have h := (hasDerivAt_id u).add ((h1_deriv u hu).log (h1_pos u).ne')
  refine h.congr_deriv ?_
  unfold wu
  have hb := bm_pos u hu
  rw [h1_bm u hu]; unfold br
  field_simp; ring

lemma wu_anti : AntitoneOn wu (Set.Ioi 0) := by
  have hd : ∀ u ∈ Set.Ioi (0:ℝ), HasDerivAt wu (-(1 / u ^ 2) + br u) u := by
    intro u hu
    have hu' : u ≠ 0 := (Set.mem_Ioi.1 hu).ne'
    have h := ((hasDerivAt_inv hu').sub (bm_deriv u hu))
    have e : wu = fun u => u⁻¹ - bm u := by funext u; unfold wu; rw [one_div]
    rw [e]
    refine h.congr_deriv ?_
    rw [one_div]; ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun u hu => (hd u hu).continuousAt.continuousWithinAt) (fun u hu => ?_) fun u hu => ?_
  · rw [interior_Ioi] at hu; exact (hd u hu).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hu
    rw [(hd u hu).deriv]
    have hu0 : 0 < u := hu
    have h := h2_le u hu0.le
    rw [h2_br u hu0] at h
    have : br u ≤ 1 / u ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    linarith

lemma wu_nonneg (u : ℝ) (hu : 0 < u) : 0 ≤ wu u := by
  unfold wu bm
  have := Real.add_one_le_exp u
  have := em_pos u hu
  exact sub_nonneg.2 (one_div_le_one_div_of_le hu (by linarith))

lemma alt_sum (d : ℕ → ℝ) (hd : Antitone d) (h0 : ∀ j, 0 ≤ d j) (n : ℕ) : |∑ j ∈ range n, eps j * d j| ≤ 2 * d 0 := by
  have hev : ∀ m, |∑ j ∈ range (2 * m), eps j * d j| ≤ d 0 - d (2 * m) := by
    intro m
    rw [tm1]
    refine (tm_abs _ m).trans ?_
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have a1 := hd (show 2 * m ≤ 2 * m + 1 by omega)
      have a2 := hd (show 2 * m + 1 ≤ 2 * (m + 1) by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have := hev m
    have := h0 (2 * m)
    have := h0 0
    linarith
  · rw [sum_range_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, eps_abs, one_mul, abs_of_nonneg (h0 _)]
    have := hev m
    have := h0 0
    linarith

lemma Ku_sum (s : ℝ) (hs : 0 < s) (n : ℕ) : |∑ k ∈ range (2 * n), eps k * Ku (s * k)| ≤ 2 * s := by
  have hm : ∀ j : ℕ, ∃ c, s * (2 * j) < c ∧ c < s * (2 * j + 1) ∧ Ku (s * (2 * j + 1)) - Ku (s * (2 * j)) = s * wu c := by
    intro j
    have hj : (0:ℝ) ≤ j := by positivity
    obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope Ku wu (show s * (2 * j) < s * (2 * j + 1) by nlinarith) Ku_cont.continuousOn
      (fun x hx => Ku_deriv x (lt_of_le_of_lt (by positivity) hx.1))
    refine ⟨c, hc.1, hc.2, ?_⟩
    have : s * (2 * (j:ℝ) + 1) - s * (2 * j) = s := by ring
    rw [this, eq_div_iff hs.ne'] at h2
    linarith
  choose c c1 c2 c3 using hm
  have cpos : ∀ j : ℕ, 0 < c j := fun j => lt_of_le_of_lt (by positivity) (c1 j)
  rw [tm1 (fun k => Ku (s * k))]
  have e : ∑ j ∈ range n, eps j * (Ku (s * ((2 * j : ℕ):ℝ)) - Ku (s * ((2 * j + 1 : ℕ):ℝ))) = -∑ j ∈ range n, eps j * (s * wu (c j)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← c3]; push_cast; ring
  rw [e, abs_neg]
  have hanti : Antitone fun j => s * wu (c j) := by
    refine antitone_nat_of_succ_le fun j => mul_le_mul_of_nonneg_left (wu_anti (cpos j) (cpos (j+1)) ?_) hs.le
    have a1 := c2 j
    have a2 := c1 (j+1)
    push_cast at a2
    nlinarith
  refine (alt_sum _ hanti (fun j => mul_nonneg hs.le (wu_nonneg _ (cpos j))) n).trans ?_
  have h0 : s * wu (c 0) = Ku s := by
    rw [← c3 0]; simp [Ku_zero]
  rw [h0]
  have : Ku s ≤ s := by
    unfold Ku
    have := Real.log_nonpos (h1_pos s).le (h1_le s hs.le)
    linarith
  linarith

noncomputable def Lam (n : ℕ) : ℝ := ∑ k ∈ range (2 * n), eps k * Real.log k

lemma eps_sum (n : ℕ) : ∑ k ∈ range (2 * n), eps k = 0 := by
  have := tm1 (fun _ => 1) n
  simpa using this

lemma Ee_eq {n : ℕ} (hn : 1000 ≤ n) : Ee n - Real.log (S n) = ∑ k ∈ range (2 * n), eps k * Ku (S n * k) - Lam n + eps (2 * n) * GG (S n * (2 * n : ℕ)) := by
  have hs := S_pos hn
  set f : ℕ → ℝ := fun k => eps k * (if k = 0 then 0 else GG (S n * k)) with hf
  have h1 := sum_range_succ' f (2 * n)
  rw [sum_range_succ] at h1
  have e0 : f 0 = 0 := by simp [hf]
  have e1 : ∑ i ∈ range (2 * n), f (i+1) = Ee n := by
    unfold Ee
    refine sum_congr rfl fun i _ => ?_
    simp only [hf]
    rw [if_neg (Nat.succ_ne_zero i)]; push_cast; rfl
  have e2 : f (2 * n) = eps (2 * n) * GG (S n * (2 * n : ℕ)) := by
    simp only [hf]; rw [if_neg (by omega)]
  have e3 : ∑ k ∈ range (2 * n), f k = ∑ k ∈ range (2 * n), eps k * Ku (S n * k) - Lam n + Real.log (S n) := by
    have h3 : ∀ k ∈ range (2 * n), f k = eps k * Ku (S n * k) - eps k * Real.log k - eps k * Real.log (S n) + (if k = 0 then Real.log (S n) else 0) := by
      intro k _
      simp only [hf]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [Ku_zero, eps_zero]
      · have hk0 : (0:ℝ) < k := by exact_mod_cast hk
        rw [if_neg hk.ne', if_neg hk.ne', Ku_eq _ (by positivity), Real.log_mul hs.ne' hk0.ne']; ring
    rw [sum_congr rfl h3, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, eps_sum, zero_mul, sub_zero,
      sum_ite_eq' , if_pos (mem_range.2 (by omega))]
    rfl
  rw [e0, e1, e2, e3] at h1
  linarith

/-! ### the Thue-Morse constant -/

noncomputable def Fd : ℕ → ℕ → ℝ → ℝ
  | 0, 0, x => Real.log x
  | 0, l + 1, x => (-1) ^ l * (l.factorial : ℝ) / x ^ (l + 1)
  | m + 1, l, x => 2 ^ l * (Fd m l (2 * x) - Fd m l (2 * x + 1))

lemma Fd_succ (m l : ℕ) (x : ℝ) : Fd (m+1) l x = 2 ^ l * (Fd m l (2 * x) - Fd m l (2 * x + 1)) := by
  cases l <;> simp [Fd]

lemma Fd_deriv (m : ℕ) : ∀ (l : ℕ) (x : ℝ), 0 < x → HasDerivAt (Fd m l) (Fd m (l+1) x) x := by
  induction m with
  | zero =>
    intro l x hx
    cases l with
    | zero =>
      have e : Fd 0 0 = Real.log := by funext y; simp [Fd]
      rw [e]
      refine (Real.hasDerivAt_log hx.ne').congr_deriv ?_
      simp [Fd]
    | succ l =>
      have e : Fd 0 (l+1) = fun y => (-1) ^ l * (l.factorial : ℝ) * (y ^ (l+1))⁻¹ := by
        funext y; simp [Fd, div_eq_mul_inv]
      rw [e]
      have h := ((hasDerivAt_pow (l+1) x).inv (pow_pos hx _).ne').const_mul ((-1) ^ l * (l.factorial : ℝ))
      refine h.congr_deriv ?_
      simp only [Fd, Nat.factorial_succ, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring
  | succ m ih =>
    intro l x hx
    have e : Fd (m+1) l = fun y => 2 ^ l * (Fd m l (2 * y) - Fd m l (2 * y + 1)) := by funext y; exact Fd_succ m l y
    rw [e, Fd_succ]
    have a1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
    have a2 : HasDerivAt (fun y : ℝ => 2 * y + 1) 2 x := a1.add_const 1
    have b1 := (ih l (2 * x) (by positivity)).comp x a1
    have b2 := (ih l (2 * x + 1) (by positivity)).comp x a2
    refine ((b1.sub b2).const_mul (2 ^ l)).congr_deriv ?_
    rw [pow_succ]; ring

lemma Fd_bound (m : ℕ) : ∀ (l : ℕ), 1 ≤ l + m → ∀ x : ℝ, 0 < x → |Fd m l x| ≤ ((l + m - 1).factorial : ℝ) * (1/2) ^ (m * (m+1) / 2) / x ^ (l + m) := by
  induction m with
  | zero =>
    intro l hl x hx
    obtain ⟨l, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    simp only [Fd, add_zero, Nat.add_sub_cancel, zero_mul, Nat.zero_div, pow_zero, mul_one]
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (l.factorial:ℝ)), abs_of_pos (by positivity)]
  | succ m ih =>
    intro l _ x hx
    obtain ⟨c, hc, h2⟩ := exists_hasDerivAt_eq_slope (Fd m l) (Fd m (l+1)) (show 2 * x < 2 * x + 1 by linarith)
      (fun y hy => (Fd_deriv m l y (by linarith [hy.1])).continuousAt.continuousWithinAt) (fun y hy => Fd_deriv m l y (by linarith [hy.1]))
    rw [add_sub_cancel_left, div_one] at h2
    have h3 := ih (l+1) (by omega) c (by linarith [hc.1])
    have h4 : |Fd m (l+1) c| ≤ ((l + 1 + m - 1).factorial : ℝ) * (1/2) ^ (m * (m+1) / 2) / (2 * x) ^ (l + 1 + m) := by
      refine h3.trans ?_
      gcongr
      exact hc.1.le
    rw [Fd_succ, show Fd m l (2 * x) - Fd m l (2 * x + 1) = -Fd m (l+1) c by rw [h2]; ring, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 ^ l)]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
    have e1 : (m + 1) * (m + 1 + 1) / 2 = m * (m+1) / 2 + (m + 1) := by
      rw [show (m+1) * (m+1+1) = m * (m+1) + (m+1) * 2 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
    rw [e1, show l + 1 + m - 1 = l + (m+1) - 1 by omega, show l + 1 + m = l + (m + 1) by ring, mul_pow, pow_add (2:ℝ) l (m+1), pow_add ((1:ℝ)/2)]
    have : ((1:ℝ)/2) ^ (m+1) = 1 / 2 ^ (m+1) := by rw [div_pow, one_pow]
    rw [this]
    field_simp

lemma Fd_sum1 (m M : ℕ) : ∑ k ∈ range (2 * M), eps k * Fd m 0 k = ∑ j ∈ range M, eps j * Fd (m+1) 0 j := by
  rw [tm1 (fun k => Fd m 0 k)]
  refine sum_congr rfl fun j _ => ?_
  rw [Fd_succ]; push_cast; ring

lemma Fd_sum (m : ℕ) : ∀ M, ∑ k ∈ range (2 ^ m * M), eps k * Real.log k = ∑ j ∈ range M, eps j * Fd m 0 j := by
  induction m with
  | zero => intro M; simp [Fd]
  | succ m ih =>
    intro M
    rw [← Fd_sum1, ← ih, ← mul_assoc, ← pow_succ]

noncomputable def C8 : ℝ := 5040 * (1/2) ^ 36

lemma Fd8 (j : ℕ) (hj : 1 ≤ j) : |eps j * Fd 8 0 j| ≤ C8 / (j:ℝ) ^ 8 := by
  have h := Fd_bound 8 0 (by norm_num) j (by exact_mod_cast hj)
  rw [abs_mul, eps_abs, one_mul]
  refine h.trans (le_of_eq ?_)
  unfold C8
  norm_num [Nat.factorial]

lemma Fd8_sum : Summable fun j : ℕ => eps j * Fd 8 0 j := by
  rw [← summable_nat_add_iff 1]
  have h1 : Summable fun j : ℕ => C8 * (1 / ((j + 1 : ℕ):ℝ) ^ 8) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 8))).mul_left C8
  refine Summable.of_norm_bounded h1 fun j => ?_
  rw [Real.norm_eq_abs]
  refine (Fd8 (j+1) (by omega)).trans (le_of_eq (by ring))

noncomputable def LL : ℝ := ∑' j : ℕ, eps j * Fd 8 0 j

lemma Lam_lim : Tendsto Lam atTop (𝓝 LL) := by
  have hq : Tendsto (fun n : ℕ => n / 128) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have h1 := Fd8_sum.hasSum.tendsto_sum_nat.comp hq
  have h2 : Tendsto (fun n : ℕ => Lam n - ∑ j ∈ range (n / 128), eps j * Fd 8 0 j) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => 1 / ((n / 128 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hq)
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hq.eventually_ge_atTop 1] with n hn
    have hle : 128 * (n / 128) ≤ n := Nat.mul_div_le n 128
    have e1 : Lam n = ∑ j ∈ range n, eps j * Fd 1 0 j := by
      have := Fd_sum 1 n
      rw [pow_one] at this
      exact this
    have e2 : ∑ j ∈ range (n / 128), eps j * Fd 8 0 j = ∑ j ∈ range (128 * (n / 128)), eps j * Fd 1 0 j := by
      rw [← Fd_sum 8, ← Fd_sum 1]
      congr 2
      ring
    rw [e1, e2, ← sum_range_add_sum_Ico _ hle, add_sub_cancel_left, Real.norm_eq_abs]
    have hq0 : (1:ℝ) ≤ ((n / 128 : ℕ) : ℝ) := by exact_mod_cast hn
    have h3 : ∀ j ∈ Ico (128 * (n / 128)) n, |eps j * Fd 1 0 j| ≤ 1 / (256 * ((n / 128 : ℕ) : ℝ)) := by
      intro j hj
      have hj1 := (mem_Ico.1 hj).1
      have hj2 : (128:ℝ) * ((n / 128 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj1
      have hj0 : (0:ℝ) < j := by linarith
      have h := Fd_bound 1 0 (by norm_num) j hj0
      rw [abs_mul, eps_abs, one_mul]
      refine h.trans ?_
      have e3 : ((0 + 1 - 1 : ℕ).factorial : ℝ) * (1 / 2) ^ (1 * (1 + 1) / 2) / (j:ℝ) ^ (0 + 1) = 1 / (2 * j) := by
        norm_num [Nat.factorial]
        field_simp
      rw [e3]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ h3).trans ?_)
    rw [Nat.card_Ico, nsmul_eq_mul]
    have h4 : ((n - 128 * (n / 128) : ℕ) : ℝ) ≤ 128 := by exact_mod_cast (by omega : n - 128 * (n / 128) ≤ 128)
    calc ((n - 128 * (n / 128) : ℕ) : ℝ) * (1 / (256 * ((n / 128 : ℕ) : ℝ))) ≤ 128 * (1 / (256 * ((n / 128 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 1/2 * (1 / ((n / 128 : ℕ) : ℝ)) := by field_simp; norm_num
      _ ≤ 1 / ((n / 128 : ℕ) : ℝ) := by
          have : 0 ≤ 1 / ((n / 128 : ℕ) : ℝ) := by positivity
          linarith
  have := h2.add h1
  rw [zero_add] at this
  refine this.congr fun n => ?_
  simp only [Function.comp]; ring

lemma LL_bound : |LL - Fd 10 0 0| ≤ 6 / 10 ^ 12 := by
  have e : ∑ j ∈ range 4, eps j * Fd 8 0 j = Fd 10 0 0 := by
    have h1 := Fd_sum1 8 2
    have h2 := Fd_sum1 9 1
    norm_num at h1 h2
    rw [h1, h2, eps_zero, one_mul]
  have hC : (0:ℝ) < C8 := by unfold C8; positivity
  have hpart : ∀ N, 4 ≤ N → |∑ j ∈ range N, eps j * Fd 8 0 j - Fd 10 0 0| ≤ C8 / 4096 * (1/3) := by
    intro N hN
    rw [← e, ← sum_range_add_sum_Ico _ hN, add_sub_cancel_left]
    have h1 : ∀ N, 4 ≤ N → ∑ j ∈ Ico 4 N, |eps j * Fd 8 0 j| ≤ C8 / 4096 * (1/3 - 1 / ((N:ℝ) - 1)) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base => norm_num
      | succ N hN ih =>
        rw [sum_Ico_succ_top hN]
        have hN' : (4:ℝ) ≤ N := by exact_mod_cast hN
        have h2 := Fd8 N (by omega)
        have h3 : C8 / (N:ℝ) ^ 8 ≤ C8 / 4096 * (1 / ((N:ℝ) - 1) - 1 / N) := by
          have e1 : 1 / ((N:ℝ) - 1) - 1 / N = 1 / (((N:ℝ) - 1) * N) := by
            have : (N:ℝ) - 1 ≠ 0 := by linarith
            field_simp; ring
          rw [e1, div_mul_div_comm, mul_one]
          refine div_le_div_of_nonneg_left hC.le (by nlinarith) ?_
          have h6 : (4:ℝ) ^ 6 ≤ (N:ℝ) ^ 6 := pow_le_pow_left₀ (by norm_num) hN' 6
          norm_num at h6
          calc 4096 * (((N:ℝ) - 1) * N) ≤ (N:ℝ) ^ 6 * (N * N) := mul_le_mul h6 (by nlinarith) (by nlinarith) (by positivity)
            _ = (N:ℝ) ^ 8 := by ring
        have e2 : ((N + 1 : ℕ):ℝ) - 1 = N := by push_cast; ring
        rw [e2]
        have : C8 / 4096 * (1/3 - 1 / (N:ℝ)) = C8 / 4096 * (1/3 - 1 / ((N:ℝ) - 1)) + C8 / 4096 * (1 / ((N:ℝ) - 1) - 1 / N) := by ring
        linarith
    refine (abs_sum_le_sum_abs _ _).trans ((h1 N hN).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (4:ℝ) ≤ N := by exact_mod_cast hN
    have : 0 ≤ 1 / ((N:ℝ) - 1) := by
      refine one_div_nonneg.2 ?_
      linarith
    linarith
  have hl := (Fd8_sum.hasSum.tendsto_sum_nat.sub_const (Fd 10 0 0)).abs
  refine (le_of_tendsto hl ((eventually_ge_atTop 4).mono hpart)).trans ?_
  unfold C8; norm_num

/-- numerator and denominator of the Thue-Morse product -/
def nd : ℕ → ℕ → ℕ × ℕ
  | 0, x => (if x = 0 then 1 else x, 1)
  | m + 1, x => ((nd m (2 * x)).1 * (nd m (2 * x + 1)).2, (nd m (2 * x)).2 * (nd m (2 * x + 1)).1)

lemma nd_pos (m : ℕ) : ∀ x, 0 < (nd m x).1 ∧ 0 < (nd m x).2 := by
  induction m with
  | zero =>
    intro x
    simp only [nd]
    split_ifs <;> constructor <;> omega
  | succ m ih =>
    intro x
    simp only [nd]
    exact ⟨Nat.mul_pos (ih _).1 (ih _).2, Nat.mul_pos (ih _).2 (ih _).1⟩

lemma Fd_nd (m : ℕ) : ∀ x : ℕ, Fd m 0 x = Real.log (nd m x).1 - Real.log (nd m x).2 := by
  induction m with
  | zero =>
    intro x
    simp only [nd, Fd]
    split_ifs with h
    · subst h; simp
    · simp
  | succ m ih =>
    intro x
    have p1 := nd_pos m (2 * x)
    have p2 := nd_pos m (2 * x + 1)
    have i1 := ih (2 * x)
    have i2 := ih (2 * x + 1)
    push_cast at i1 i2
    rw [Fd_succ, i1, i2]
    simp only [nd]
    push_cast
    rw [Real.log_mul (by exact_mod_cast p1.1.ne') (by exact_mod_cast p2.2.ne'), Real.log_mul (by exact_mod_cast p1.2.ne') (by exact_mod_cast p2.1.ne')]
    ring

lemma nd_num : 1628160129718340372 * (nd 10 0).2 ≤ (nd 10 0).1 * 10 ^ 18 ∧ (nd 10 0).1 * 10 ^ 18 ≤ (1628160129718340372 + 1) * (nd 10 0).2 := by
  decide +kernel

lemma expL : (1628160129718340372 / 10 ^ 18 : ℝ) ^ 4 * (1 - 24 / 10 ^ 12) ≤ Real.exp (4 * LL) ∧ Real.exp (4 * LL) ≤ ((1628160129718340372 + 1) / 10 ^ 18 : ℝ) ^ 4 / (1 - 24 / 10 ^ 12) := by
  have hb := abs_le.1 LL_bound
  have p := nd_pos 10 0
  have h := Fd_nd 10 0
  rw [Nat.cast_zero] at h
  have p1 : (0:ℝ) < (nd 10 0).1 := by exact_mod_cast p.1
  have p2 : (0:ℝ) < (nd 10 0).2 := by exact_mod_cast p.2
  have hR : Real.exp (Fd 10 0 0) = (nd 10 0).1 / (nd 10 0).2 := by
    rw [h, Real.exp_sub, Real.exp_log p1, Real.exp_log p2]
  obtain ⟨n1, n2⟩ := nd_num
  have n1' : (1628160129718340372 : ℝ) * (nd 10 0).2 ≤ (nd 10 0).1 * 10 ^ 18 := by exact_mod_cast n1
  have n2' : ((nd 10 0).1 : ℝ) * 10 ^ 18 ≤ (1628160129718340372 + 1) * (nd 10 0).2 := by exact_mod_cast n2
  have r1 : (1628160129718340372 / 10 ^ 18 : ℝ) ≤ Real.exp (Fd 10 0 0) := by rw [hR, div_le_div_iff₀ (by positivity) p2]; exact n1'
  have r2 : Real.exp (Fd 10 0 0) ≤ ((1628160129718340372 + 1) / 10 ^ 18 : ℝ) := by rw [hR, div_le_div_iff₀ p2 (by positivity)]; exact n2'
  have e4 : Real.exp (4 * Fd 10 0 0) = Real.exp (Fd 10 0 0) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
  constructor
  · calc (1628160129718340372 / 10 ^ 18 : ℝ) ^ 4 * (1 - 24 / 10 ^ 12) ≤ Real.exp (Fd 10 0 0) ^ 4 * Real.exp (-(24 / 10 ^ 12)) := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) r1 4) ?_ (by norm_num) (by positivity)
          have := Real.add_one_le_exp (-(24 / 10 ^ 12 : ℝ))
          linarith
      _ = Real.exp (4 * Fd 10 0 0 + -(24 / 10 ^ 12)) := by rw [Real.exp_add, e4]
      _ ≤ Real.exp (4 * LL) := Real.exp_le_exp.2 (by linarith [hb.1])
  · rw [le_div_iff₀ (by norm_num)]
    calc Real.exp (4 * LL) * (1 - 24 / 10 ^ 12) ≤ Real.exp (4 * LL) * Real.exp (-(24 / 10 ^ 12)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := Real.add_one_le_exp (-(24 / 10 ^ 12 : ℝ))
          linarith
      _ = Real.exp (4 * LL + -(24 / 10 ^ 12)) := by rw [Real.exp_add]
      _ ≤ Real.exp (4 * Fd 10 0 0) := Real.exp_le_exp.2 (by linarith [hb.2])
      _ ≤ _ := by rw [e4]; exact pow_le_pow_left₀ (Real.exp_pos _).le r2 4

/-! ### the limit -/

lemma U_top : Tendsto (fun n : ℕ => S n * (2 * n : ℕ)) atTop atTop := by
  have h := inv_s_top.const_mul_atTop (show 0 < 2 * κ by linarith [κ_pos])
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have hs := S_pos hn
  have := S_sq_n hn
  push_cast
  rw [← this]; field_simp

lemma Ee_lim : Tendsto (fun n => Ee n - Real.log (S n)) atTop (𝓝 (-LL)) := by
  have h1 : Tendsto (fun n => ∑ k ∈ range (2 * n), eps k * Ku (S n * k)) atTop (𝓝 0) := by
    have hb := S_tendsto.const_mul 2
    rw [mul_zero] at hb
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [good_ev] with n hn
    rw [Real.norm_eq_abs]; exact Ku_sum _ (S_pos hn) n
  have h2 : Tendsto (fun n : ℕ => eps (2 * n) * GG (S n * (2 * n : ℕ))) atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => GG (S n * (2 * n : ℕ))) atTop (𝓝 0) := by
      unfold GG
      have := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp U_top).const_sub 1).log (by norm_num)
      rw [sub_zero, Real.log_one] at this
      have := this.neg
      rw [neg_zero] at this
      exact this
    have h4 := h3.abs
    rw [abs_zero] at h4
    refine squeeze_zero_norm (fun n => ?_) h4
    rw [norm_mul, Real.norm_eq_abs, eps_abs, one_mul, Real.norm_eq_abs]
  have h := (h1.sub Lam_lim).add h2
  rw [zero_sub, add_zero] at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  rw [Ee_eq hn]

noncomputable def Xn (n : ℕ) : ℝ := (count n : ℝ) * Real.rpow (n : ℝ) (5/8) / Real.exp (Real.pi * Real.sqrt ((n : ℝ)/3))

lemma Xn_nonneg (n : ℕ) : 0 ≤ Xn n := by
  unfold Xn
  have : 0 ≤ Real.rpow (n : ℝ) (5/8) := Real.rpow_nonneg (by positivity) _
  positivity

lemma X8 : Tendsto (fun n => Xn n ^ 8) atTop (𝓝 (Real.exp (4 * LL) / (12288 * π ^ 4))) := by
  have hp := Real.pi_pos
  have hκ := κ_pos
  have hI : Tendsto (fun n => (∫ t, Kk n t).re) atTop (𝓝 (Real.sqrt (2 * π))) := by
    have := (Complex.continuous_re.tendsto _).comp Kk_int
    rwa [Complex.ofReal_re] at this
  have hW := Z_lim.comp two_top
  have hB := Ee_lim.neg.rexp
  rw [neg_neg] at hB
  have h := (((hW.pow 4).mul (hB.pow 4)).mul_const (κ / (64 * π ^ 2))).mul ((hI.pow 8).div_const ((2 * π) ^ 8))
  have hval : (1:ℝ) ^ 4 * Real.exp LL ^ 4 * (κ / (64 * π ^ 2)) * (Real.sqrt (2 * π) ^ 8 / (2 * π) ^ 8) = Real.exp (4 * LL) / (12288 * π ^ 4) := by
    have e1 : Real.sqrt (2 * π) ^ 8 = (2 * π) ^ 4 := by
      rw [show Real.sqrt (2 * π) ^ 8 = (Real.sqrt (2 * π) ^ 2) ^ 4 by ring, Real.sq_sqrt (by positivity)]
    have e2 : Real.exp (4 * LL) = Real.exp LL ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [e1, e2]
    unfold κ
    field_simp
    norm_num
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [good_ev] with n hn
  have hs := S_pos hn
  have hτ := tau_pos hn
  have hn0 : (0:ℝ) < n := by have : 0 < n := by omega
                             exact_mod_cast this
  have hm := main_re hn
  have hZ := Zod_sq hn
  have hsq := S_sq_n hn
  simp only [Function.comp]
  set I := (∫ t, Kk n t).re with hIdef
  have hexp : π * Real.sqrt ((n:ℝ)/3) = 2 * (S n * n) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow]
    have : S n ^ 2 * (n:ℝ) ^ 2 = κ * n := by rw [← hsq]; ring
    rw [this]; unfold κ; ring
  have hcnt : (count n : ℝ) = Zod n * τ n * I * Real.exp (S n * n) / (2 * π) := by
    rw [eq_div_iff (by positivity), ← hm, Real.exp_neg]
    have := Real.exp_pos (S n * n)
    field_simp
  have hr : (Real.rpow (n : ℝ) (5/8)) ^ 8 = (n:ℝ) ^ 5 := by
    show ((n:ℝ) ^ ((5:ℝ)/8)) ^ 8 = (n:ℝ) ^ 5
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hX : Xn n ^ 8 = (Zod n ^ 2 * Real.exp (-(2 * (S n * n)))) ^ 4 * (τ n ^ 2) ^ 4 * I ^ 8 * n ^ 5 / (2 * π) ^ 8 := by
    unfold Xn
    rw [div_pow, mul_pow, hr, hcnt, hexp, Real.exp_neg, two_mul (S n * n), Real.exp_add]
    have := Real.exp_pos (S n * n)
    field_simp
  have hBv : Real.exp (-(Ee n - Real.log (S n))) = Real.exp (-Ee n) * S n := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hs]; ring
  have hSS : ss (2 * n) = S n := rfl
  rw [hX, hBv, hSS, ← hZ, tau_sq hn]
  have hsqrt : Real.sqrt (2 * π / S n) ^ 4 = (2 * π / S n) ^ 2 := by
    rw [show Real.sqrt (2 * π / S n) ^ 4 = (Real.sqrt (2 * π / S n) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
  have hce : Real.exp (-(S n * ((2 * n : ℕ):ℝ))) = Real.exp (-(2 * (S n * n))) := by congr 1; push_cast; ring
  rw [hce, mul_pow _ (Real.sqrt _), hsqrt, Real.exp_neg (Ee n)]
  have hE := Real.exp_pos (Ee n)
  have hF := Real.exp_pos (-(2 * (S n * n)))
  generalize Real.exp (-(2 * (S n * n))) = F at *
  generalize Real.exp (Ee n) = E at *
  have hk5 : κ ^ 5 = S n ^ 10 * n ^ 5 := by rw [← hsq]; ring
  field_simp
  rw [hk5]
  ring

end Odi

open Odi Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a067590.main := by
  have hp := Real.pi_pos
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  obtain ⟨e1, e2⟩ := expL
  set C := Real.exp (4 * LL) / (12288 * Real.pi ^ 4) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C ^ ((1:ℝ)/8), ?_, ?_, ?_⟩
  · have h : (221864833 / 1000000000 : ℝ) ^ 8 ≤ C := by
      rw [hC, le_div_iff₀ (by positivity)]
      refine le_trans ?_ e1
      have : Real.pi ^ 4 ≤ (3.14159265358979323847 : ℝ) ^ 4 := pow_le_pow_left₀ hp.le p2.le 4
      calc (221864833 / 1000000000 : ℝ) ^ 8 * (12288 * Real.pi ^ 4) ≤ (221864833 / 1000000000 : ℝ) ^ 8 * (12288 * (3.14159265358979323847 : ℝ) ^ 4) := by gcongr
        _ ≤ _ := by norm_num
    have h2 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/8)
    refine le_trans (le_of_eq ?_) h2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · have h : C < (221864834 / 1000000000 : ℝ) ^ 8 := by
      rw [hC, div_lt_iff₀ (by positivity)]
      refine lt_of_le_of_lt e2 ?_
      have : (3.14159265358979323846 : ℝ) ^ 4 ≤ Real.pi ^ 4 := pow_le_pow_left₀ (by norm_num) p1.le 4
      calc _ < (221864834 / 1000000000 : ℝ) ^ 8 * (12288 * (3.14159265358979323846 : ℝ) ^ 4) := by norm_num
        _ ≤ _ := by gcongr
    have h2 := Real.rpow_lt_rpow hC0 h (by norm_num : (0:ℝ) < 1/8)
    refine lt_of_lt_of_eq h2 ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  · have h := X8.rpow_const (p := (1:ℝ)/8) (Or.inr (by norm_num))
    refine h.congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Xn_nonneg n), show ((8:ℕ):ℝ) * (1/8) = 1 by norm_num, Real.rpow_one]
    rfl
