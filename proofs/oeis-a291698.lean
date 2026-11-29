import OMAStatements.S_oeis_a291698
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


/-! ### parameters -/

noncomputable def el (n : ℕ) : ℝ := Real.log n
noncomputable def LL (n : ℕ) : ℝ := el n ^ 2 / 2 + 2 * κ
noncomputable def ss (n : ℕ) : ℝ := Real.sqrt (LL n / n)
noncomputable def pk (n i : ℕ) : ℝ := P (ss n * (i + 1) - el n)
noncomputable def rk (n i : ℕ) : ℝ := r (ss n * (i + 1) - el n)
noncomputable def τ (n : ℕ) : ℝ := Real.sqrt (ss n ^ 3 / (2 * LL n))
noncomputable def mu (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) * pk n i
noncomputable def V (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * rk n i
noncomputable def S3 (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ) + 1) ^ 3 * rk n i
noncomputable def lZ (n : ℕ) : ℝ := ∑ i ∈ range n, g (ss n * (i + 1) - el n)

structure Good (n : ℕ) : Prop where
  l2 : 2 ≤ el n
  ln : 36 * el n ^ 2 ≤ n

lemma log_pow_small (k : ℕ) : Tendsto (fun n : ℕ => Real.log n ^ k / (n:ℝ)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / (k + 1) by positivity)).pow (n := k + 1) (by omega)
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (𝓝 0) := by
    have h3 := h.tendsto_div_nhds_zero
    have hl : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := by
      filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx using hx
    refine squeeze_zero' ?_ ?_ h3
    · filter_upwards [hl, eventually_gt_atTop 0] with x hx h0
      positivity
    · filter_upwards [hl, eventually_gt_atTop 0] with x hx h0
      have e : (x ^ ((1:ℝ) / (k + 1))) ^ (k + 1) = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; push_cast
        rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]
      rw [e]
      exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hx (by omega)) h0.le
  exact h2.comp tendsto_natCast_atTop_atTop

lemma good_ev : ∀ᶠ n : ℕ in atTop, Good n := by
  have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2:ℝ)
  have h2 := (log_pow_small 2).eventually (gt_mem_nhds (show (0:ℝ) < 1/36 by norm_num))
  filter_upwards [h1, h2, eventually_gt_atTop 0] with n a1 a2 a3
  have hn0 : (0:ℝ) < n := by exact_mod_cast a3
  refine ⟨a1, ?_⟩
  rw [div_lt_iff₀ hn0] at a2
  unfold el; linarith

lemma κ_bd : 2 * κ ≤ 2 ∧ 0 < κ := by
  have := Real.pi_pos
  have := Real.pi_lt_d2
  unfold κ
  constructor
  · nlinarith
  · positivity

section good
variable {n : ℕ} (hn : Good n)
include hn

lemma n_pos : (0:ℝ) < n := by
  have := hn.l2; have := hn.ln
  nlinarith

lemma L_bd : el n ^ 2 / 2 ≤ LL n ∧ LL n ≤ el n ^ 2 ∧ 0 < LL n ∧ 2 ≤ LL n := by
  have := κ_bd; have hκ := κ_bd.2; have := hn.l2
  unfold LL
  refine ⟨by linarith, by nlinarith, by positivity, by nlinarith⟩

lemma s_sq : ss n ^ 2 = LL n / n := Real.sq_sqrt (div_nonneg (L_bd hn).2.2.1.le (n_pos hn).le)
lemma s_pos : 0 < ss n := Real.sqrt_pos.2 (div_pos (L_bd hn).2.2.1 (n_pos hn))
lemma s_sq_n : ss n ^ 2 * n = LL n := by rw [s_sq hn, div_mul_cancel₀ _ (n_pos hn).ne']
lemma s_le : ss n ≤ 1 / 6 := by
  have h := s_sq_n hn
  have := (L_bd hn).2.1
  have := hn.ln
  have h0 := n_pos hn
  have : ss n ^ 2 ≤ (1/6) ^ 2 := by
    by_contra hc
    have := not_le.1 hc
    nlinarith
  exact le_of_sq_le_sq this (by norm_num)
lemma inv_n_le : 1 / (n:ℝ) ≤ ss n ^ 2 := by
  rw [s_sq hn]
  exact div_le_div_of_nonneg_right (by linarith [(L_bd hn).2.2.2]) (n_pos hn).le
lemma U_sq : (ss n * n) ^ 2 = LL n * n := by rw [mul_pow, ← s_sq_n hn]; ring
lemma U_ge : 4 * el n ≤ ss n * n := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (s_pos hn).le (n_pos hn).le)
  rw [U_sq hn]
  have := (L_bd hn).1
  have := hn.ln
  have := hn.l2
  have h0 := n_pos hn
  have h32 : (32:ℝ) ≤ n := by nlinarith
  calc (4 * el n) ^ 2 = el n ^ 2 / 2 * 32 := by ring
    _ ≤ LL n * n := mul_le_mul (L_bd hn).1 h32 (by norm_num) (L_bd hn).2.2.1.le

lemma exp_el : Real.exp (el n) = n := Real.exp_log (n_pos hn)
lemma exp_neg_el : Real.exp (-el n) = 1 / n := by rw [Real.exp_neg, exp_el hn, one_div]
lemma exp_U : Real.exp (-(ss n * n - el n)) ≤ 1 / (n:ℝ) ^ 3 := by
  have e : (1:ℝ) / (n:ℝ) ^ 3 = Real.exp (-(3 * el n)) := by
    rw [show -(3 * el n) = ((3:ℕ):ℝ) * (-el n) by push_cast; ring, Real.exp_nat_mul, exp_neg_el hn, div_pow, one_pow]
  rw [e]
  exact Real.exp_le_exp.2 (by linarith [U_ge hn])

lemma l_le_n : el n ^ 2 ≤ n := by have := hn.ln; nlinarith [sq_nonneg (el n)]

lemma U2_exp : (ss n * n) ^ 2 * Real.exp (-(ss n * n - el n)) ≤ 1 / n := by
  have h0 := n_pos hn
  have h1 := exp_U hn
  rw [U_sq hn]
  calc LL n * n * Real.exp (-(ss n * n - el n)) ≤ (n * n) * (1 / (n:ℝ) ^ 3) := by
        refine mul_le_mul ?_ h1 (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_right ((L_bd hn).2.1.trans (l_le_n hn)) h0.le
    _ = 1 / n := by field_simp

lemma U_one : 1 ≤ ss n * n := by have := U_ge hn; have := hn.l2; linarith

lemma Ug : 0 ≤ ss n * n * g (ss n * n - el n) ∧ ss n * n * g (ss n * n - el n) ≤ 1 / n := by
  have h1 := U_one hn
  refine ⟨mul_nonneg (by linarith) (g_nonneg _), ?_⟩
  refine le_trans ?_ (U2_exp hn)
  calc ss n * n * g (ss n * n - el n) ≤ ss n * n * Real.exp (-(ss n * n - el n)) := mul_le_mul_of_nonneg_left (g_le _) (by linarith)
    _ ≤ (ss n * n) ^ 2 * Real.exp (-(ss n * n - el n)) := mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

lemma UP : 0 ≤ (ss n * n) ^ 2 * P (ss n * n - el n) ∧ (ss n * n) ^ 2 * P (ss n * n - el n) ≤ 1 / n := by
  refine ⟨mul_nonneg (sq_nonneg _) (P_pos _).le, ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (P_le _) (sq_nonneg _)) (U2_exp hn)

lemma D_bd : LL n - 2 / n ≤ Dd (el n) (ss n * n) ∧ Dd (el n) (ss n * n) ≤ LL n := by
  have h0 := n_pos hn
  have hl := hn.l2
  have hU := U_ge hn
  have h := Dd_bounds (el n) (ss n * n) (by linarith) (by linarith)
  rw [exp_neg_el hn] at h
  have h1 : Real.exp (-(ss n * n - el n)) ≤ 1 / n := by
    refine le_trans ?_ (U2_exp hn)
    exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (U_one hn))
  refine ⟨?_, h.2⟩
  unfold LL
  have : (2:ℝ) / n = 1 / n + 1 / n := by ring
  linarith [h.1]

lemma g_neg_el : g (-el n) ≤ 2 * el n ∧ 0 ≤ g (-el n) := by
  refine ⟨?_, g_nonneg _⟩
  rw [g_neg]
  have := g_le (el n)
  rw [exp_neg_el hn] at this
  have h0 := n_pos hn
  have : 1 / (n:ℝ) ≤ 1 := (inv_n_le hn).trans (by have := s_le hn; have := s_pos hn; nlinarith)
  linarith [hn.l2]

lemma mu_bd : |mu n - n| ≤ (4 * el n + 4 * ss n) / ss n := by
  have hs := s_pos hn
  have h := sum_P (el n) (ss n) hs n
  have e : ∑ i ∈ range n, ((i:ℝ) + 1) * P (ss n * (i + 1) - el n) = mu n := rfl
  rw [e] at h
  have h1 := Ug hn
  have h2 := D_bd hn
  have h3 := inv_n_le hn
  have h4 := g_neg_el hn
  have h5 := s_sq_n hn
  have h6 : ss n * g (-el n) ≤ ss n * (2 * el n) := mul_le_mul_of_nonneg_left h4.1 hs.le
  have : (2:ℝ) / n = 2 * (1 / n) := by ring
  have key : |ss n ^ 2 * (mu n - n)| ≤ ss n * (4 * el n + 4 * ss n) := by
    have := abs_le.1 h
    rw [mul_sub, h5, abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos (by positivity)] at key
  rw [le_div_iff₀ hs]
  have : ss n * (|mu n - n| * ss n) ≤ ss n * (4 * el n + 4 * ss n) := by nlinarith
  exact le_of_mul_le_mul_left this hs

lemma V_bd : |ss n ^ 3 * V n / (2 * LL n) - 1| ≤ 10 * ss n := by
  have hs := s_pos hn
  have h := sum_r (el n) (ss n) hs n
  have e : ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * r (ss n * (i + 1) - el n) = V n := rfl
  rw [e] at h
  obtain ⟨l1, l2, l3, l4⟩ := L_bd hn
  have hl := hn.l2
  have h1 := Ug hn
  have h1' := UP hn
  have h2 := D_bd hn
  have h3 := inv_n_le hn
  have h4 := g_neg_el hn
  have hsl := s_le hn
  have : (2:ℝ) / n = 2 * (1 / n) := by ring
  have hlL : el n ≤ LL n := by nlinarith
  have hb : ss n * (2 * g (-el n) + 2 * Dd (el n) (ss n * n)) ≤ ss n * (6 * LL n) :=
    mul_le_mul_of_nonneg_left (by linarith) hs.le
  have key : |ss n ^ 3 * V n - 2 * LL n| ≤ 20 * ss n * LL n := by
    have := abs_le.1 h
    have hss : ss n ^ 2 ≤ ss n * LL n := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  rw [show ss n ^ 3 * V n / (2 * LL n) - 1 = (ss n ^ 3 * V n - 2 * LL n) / (2 * LL n) by field_simp, abs_div,
    abs_of_pos (by positivity : 0 < 2 * LL n), div_le_iff₀ (by positivity)]
  linarith

lemma S3_bd : ss n ^ 4 * S3 n ≤ 100 * el n ^ 3 := by
  have hs := s_pos hn
  have hl := hn.l2
  have h := sum_cube (el n) (ss n) hs n (by linarith)
  have e : ∑ i ∈ range n, ((i:ℝ) + 1) ^ 2 * r (ss n * (i + 1) - el n) = V n := rfl
  have e2 : ∑ i ∈ range n, ((i:ℝ) + 1) ^ 3 * r (ss n * (i + 1) - el n) = S3 n := rfl
  rw [e, e2] at h
  obtain ⟨l1, l2, l3, l4⟩ := L_bd hn
  have hV := (abs_le.1 (V_bd hn)).2
  have hsl := s_le hn
  have h1 : ss n ^ 3 * V n ≤ 6 * LL n := by
    have : ss n ^ 3 * V n / (2 * LL n) ≤ 3 := by linarith
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h2 : ss n ^ 3 * V n ≤ 6 * el n ^ 2 := by linarith
  have h3 : 4 * el n * (ss n ^ 3 * V n) ≤ 4 * el n * (6 * el n ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 8 ≤ el n ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hl 3
    linarith
  nlinarith

lemma tau_sq : τ n ^ 2 = ss n ^ 3 / (2 * LL n) :=
  Real.sq_sqrt (div_nonneg (pow_nonneg (s_pos hn).le 3) (by linarith [(L_bd hn).2.2.1]))
lemma tau_pos : 0 < τ n := Real.sqrt_pos.2 (div_pos (pow_pos (s_pos hn) 3) (by linarith [(L_bd hn).2.2.1]))
lemma tau_sq_le : τ n ^ 2 ≤ ss n ^ 3 / el n ^ 2 := by
  rw [tau_sq hn]
  have := hn.l2
  exact div_le_div_of_nonneg_left (pow_nonneg (s_pos hn).le 3) (by positivity) (by linarith [(L_bd hn).1])

lemma mu_tau : ((mu n - n) * τ n) ^ 2 ≤ 64 * ss n := by
  have hs := s_pos hn
  have hl := hn.l2
  have hsl := s_le hn
  have h1 := mu_bd hn
  have h2 : (mu n - n) ^ 2 ≤ ((8 * el n) / ss n) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (h1.trans ?_) 2
    exact div_le_div_of_nonneg_right (by linarith) hs.le
  rw [mul_pow]
  calc (mu n - n) ^ 2 * τ n ^ 2 ≤ ((8 * el n) / ss n) ^ 2 * (ss n ^ 3 / el n ^ 2) :=
        mul_le_mul h2 (tau_sq_le hn) (sq_nonneg _) (sq_nonneg _)
    _ = 64 * ss n := by field_simp; norm_num

lemma S3_nonneg : 0 ≤ S3 n := sum_nonneg fun i _ => mul_nonneg (by positivity) (r_pos _).le

lemma S3_tau : (S3 n * τ n ^ 3) ^ 2 ≤ 10000 * ss n := by
  have hs := s_pos hn
  have hl := hn.l2
  have h1 : S3 n ≤ 100 * el n ^ 3 / ss n ^ 4 := by
    rw [le_div_iff₀ (by positivity)]; linarith [S3_bd hn]
  have h2 : S3 n ^ 2 ≤ (100 * el n ^ 3 / ss n ^ 4) ^ 2 := pow_le_pow_left₀ (S3_nonneg hn) h1 2
  have h3 : (τ n ^ 2) ^ 3 ≤ (ss n ^ 3 / el n ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) (tau_sq_le hn) 3
  calc (S3 n * τ n ^ 3) ^ 2 = S3 n ^ 2 * (τ n ^ 2) ^ 3 := by ring
    _ ≤ (100 * el n ^ 3 / ss n ^ 4) ^ 2 * (ss n ^ 3 / el n ^ 2) ^ 3 := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = 10000 * ss n := by field_simp; norm_num

lemma lZ_bd : |lZ n - (ss n * n - Real.log (1 + n) / 2)| ≤ 4 * ss n := by
  have hs := s_pos hn
  have h := sum_g (el n) (ss n) hs n
  have e : ∑ i ∈ range n, g (ss n * (i + 1) - el n) = lZ n := rfl
  rw [e] at h
  have h1 := Ug hn
  have hU1 := U_one hn
  have h2 := D_bd hn
  have h3 := inv_n_le hn
  have hg0 := g_nonneg (ss n * n - el n)
  have hg : g (ss n * n - el n) ≤ ss n := by
    have : g (ss n * n - el n) ≤ ss n * n * g (ss n * n - el n) := le_mul_of_one_le_left hg0 hU1
    have := s_le hn
    nlinarith
  have hl : g (-el n) = Real.log (1 + n) := by unfold g; rw [neg_neg, exp_el hn]
  have hL : LL n / ss n = ss n * n := by rw [div_eq_iff hs.ne', ← s_sq_n hn]; ring
  have d1 : Dd (el n) (ss n * n) / ss n ≤ ss n * n := by
    exact (div_le_div_of_nonneg_right h2.2 hs.le).trans hL.le
  have d2 : ss n * n - 2 * ss n ≤ Dd (el n) (ss n * n) / ss n := by
    rw [le_div_iff₀ hs]
    have : (2:ℝ) / n = 2 * (1 / n) := by ring
    have := s_sq_n hn
    nlinarith
  rw [hl] at h
  have := abs_le.1 h
  rw [abs_le]
  constructor <;> linarith

end good

lemma s_tendsto : Tendsto ss atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.sqrt (Real.log n ^ 2 / (n:ℝ))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (log_pow_small 2)
    rwa [Real.sqrt_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun n => Real.sqrt_nonneg _) ?_ h
  filter_upwards [good_ev] with n hn
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (L_bd hn).2.1 (n_pos hn).le)

lemma of_sq_le (f : ℕ → ℝ) (C : ℝ) (h : ∀ᶠ n in atTop, f n ^ 2 ≤ C * ss n) : Tendsto f atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.sqrt (C * ss n)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (s_tendsto.const_mul C)
    rw [mul_zero, Real.sqrt_zero] at this
    exact this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [h] with n hn
  exact Real.abs_le_sqrt hn

lemma Vtau_lim : Tendsto (fun n => V n * τ n ^ 2) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := s_tendsto.const_mul 10
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [good_ev] with n hn
  rw [tau_sq hn, Real.norm_eq_abs, show V n * (ss n ^ 3 / (2 * LL n)) = ss n ^ 3 * V n / (2 * LL n) by ring]
  exact V_bd hn

/-! ### the characteristic function -/

noncomputable def Φ (n : ℕ) (θ : ℝ) : ℂ := ∏ i ∈ range n, (1 + (pk n i : ℂ) * (Complex.exp (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) - 1))
noncomputable def Ψ (n : ℕ) (t : ℝ) : ℂ := Φ n (τ n * t) * Complex.exp (-(Complex.I * (n * (τ n * t) : ℝ)))

lemma Φ_cont (n : ℕ) : Continuous (Φ n) := by unfold Φ; exact continuous_finsetProd _ fun i _ => by fun_prop
lemma Ψ_cont (n : ℕ) : Continuous (Ψ n) := by unfold Ψ; have := Φ_cont n; fun_prop

lemma clt (t : ℝ) : Tendsto (fun n => Ψ n t) atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
  set A : ℕ → ℂ := fun n => ∏ i ∈ range n, ((1 + (pk n i : ℂ) * (Complex.exp (Complex.I * (((i:ℝ) + 1) * (τ n * t) : ℝ)) - 1)) *
      Complex.exp (-(Complex.I * (pk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))) with hA
  set Bb : ℕ → ℂ := fun n => ∏ i ∈ range n, ((Real.exp (-(pk n i * (1 - pk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ) with hB
  have hBe : ∀ n, Bb n = ((Real.exp (-(V n * τ n ^ 2 * (t ^ 2 / 2))) : ℝ) : ℂ) := by
    intro n
    simp only [hB]
    rw [← Complex.ofReal_prod, ← Real.exp_sum, sum_neg_distrib]
    congr 3
    unfold V
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold rk r pk; ring
  have hBl : Tendsto Bb atTop (𝓝 ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ)) := by
    have := ((Vtau_lim.mul_const (t ^ 2 / 2)).neg.rexp)
    rw [one_mul] at this
    exact ((Complex.continuous_ofReal.tendsto _).comp this).congr fun n => (hBe n).symm
  have hAB : Tendsto (fun n => A n - Bb n) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => S3 n * τ n ^ 3) atTop (𝓝 0) :=
      of_sq_le _ 10000 (good_ev.mono fun n hn => S3_tau hn)
    have h := h0.const_mul (3 * |t| ^ 3)
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [good_ev] with n hn
    have hτ := tau_pos hn
    refine (prod_diff n _ _ (fun i => ?_) (fun i => ?_)).trans ?_
    · rw [norm_mul]
      have e1 : ‖Complex.exp (-(Complex.I * (pk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ)))‖ = 1 := by
        rw [← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal]
      rw [e1, mul_one]
      refine (factor_norm _ (P_pos _) (P_lt _) _).trans ?_
      rw [Real.exp_le_one_iff]
      have := mul_nonneg (mul_nonneg (P_pos (ss n * (i + 1) - el n)).le (sub_nonneg.2 (P_lt (ss n * (i + 1) - el n)).le))
        (sub_nonneg.2 (Real.cos_le_one (((i:ℝ) + 1) * (τ n * t))))
      linarith
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      have := mul_nonneg (mul_nonneg (P_pos (ss n * (i + 1) - el n)).le (sub_nonneg.2 (P_lt (ss n * (i + 1) - el n)).le))
        (sq_nonneg (((i:ℝ) + 1) * (τ n * t)))
      unfold pk; linarith
    · have hterm : ∀ i ∈ range n, ‖(1 + (pk n i : ℂ) * (Complex.exp (Complex.I * (((i:ℝ) + 1) * (τ n * t) : ℝ)) - 1)) *
          Complex.exp (-(Complex.I * (pk n i * (((i:ℝ) + 1) * (τ n * t)) : ℝ))) -
          ((Real.exp (-(pk n i * (1 - pk n i) * (((i:ℝ) + 1) * (τ n * t)) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
          3 * |t| ^ 3 * (((i:ℝ) + 1) ^ 3 * rk n i * τ n ^ 3) := by
        intro i _
        refine (factor _ (P_pos _) (P_lt _) _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos (by positivity : (0:ℝ) < (i:ℝ) + 1)]
        unfold rk r; ring
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [← mul_sum, ← sum_mul]; rfl
  have hph : Tendsto (fun n => Complex.exp (Complex.I * ((mu n - n) * τ n * t : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n => (mu n - n) * τ n) atTop (𝓝 0) := of_sq_le _ 64 (good_ev.mono fun n hn => mu_tau hn)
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
  have : ∑ i ∈ range n, pk n i * (((i:ℝ) + 1) * (τ n * t)) = mu n * (τ n * t) := by
    unfold mu; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [this]; push_cast; ring


/-! ### decay -/

lemma Φ_bound (n : ℕ) (W : Finset ℕ) (hW : W ⊆ range n) (hr : ∀ i ∈ W, 19/100 ≤ rk n i) (θ : ℝ) :
    ‖Φ n θ‖ ≤ Real.exp (-(19/100 * ∑ i ∈ W, (1 - Real.cos (((i:ℝ) + 1) * θ)))) := by
  unfold Φ
  rw [norm_prod]
  refine (prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => factor_norm (pk n i) (P_pos _) (P_lt _) _).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [sum_neg_distrib, neg_le_neg_iff, mul_sum]
  have h0 : ∀ i, 0 ≤ 1 - Real.cos (((i:ℝ) + 1) * θ) := fun i => sub_nonneg.2 (Real.cos_le_one _)
  calc ∑ i ∈ W, 19/100 * (1 - Real.cos (((i:ℝ) + 1) * θ)) ≤ ∑ i ∈ W, rk n i * (1 - Real.cos (((i:ℝ) + 1) * θ)) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hr i hi) (h0 i)
    _ ≤ ∑ i ∈ range n, rk n i * (1 - Real.cos (((i:ℝ) + 1) * θ)) :=
        sum_le_sum_of_subset_of_nonneg hW fun i _ _ => mul_nonneg (r_pos _).le (h0 i)
    _ = _ := rfl

noncomputable def a0 (n : ℕ) : ℕ := ⌈(el n - 1) / ss n⌉₊
noncomputable def mm (n : ℕ) : ℕ := ⌊1 / ss n⌋₊

section good2
variable {n : ℕ} (hn : Good n)
include hn

lemma mm_bd : 1 / (2 * ss n) ≤ mm n ∧ (mm n : ℝ) * ss n ≤ 1 ∧ 4 ≤ mm n := by
  have hs := s_pos hn
  have h6 := s_le hn
  have h1 : (mm n : ℝ) ≤ 1 / ss n := Nat.floor_le (by positivity)
  have h2 : 1 / ss n < mm n + 1 := Nat.lt_floor_add_one _
  have h3 : 6 ≤ 1 / ss n := by rw [le_div_iff₀ hs]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [show 1 / (2 * ss n) = 1 / ss n / 2 by field_simp]; linarith
  · rwa [le_div_iff₀ hs] at h1
  · exact Nat.le_floor (by push_cast; linarith)

lemma a0_bd : (el n - 1) ≤ a0 n * ss n ∧ a0 n * ss n ≤ el n - 1 + ss n ∧ 1 ≤ a0 n := by
  have hs := s_pos hn
  have hl := hn.l2
  have h1 : (el n - 1) / ss n ≤ a0 n := Nat.le_ceil _
  have h2 : (a0 n : ℝ) < (el n - 1) / ss n + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith) hs.le)
  refine ⟨?_, ?_, ?_⟩
  · rwa [div_le_iff₀ hs] at h1
  · have := mul_lt_mul_of_pos_right h2 hs
    rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at this
    exact this.le
  · exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos (by linarith) hs)).ne'

/-- the window -/
lemma win (j : ℕ) (hj : j < mm n) : a0 n - 1 + j < n ∧ 19/100 ≤ rk n (a0 n - 1 + j) ∧
    el n - 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ∧ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ el n + 1 := by
  have hs := s_pos hn
  have hl := hn.l2
  obtain ⟨b1, b2, b3⟩ := a0_bd hn
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hj' : (j:ℝ) + 1 ≤ mm n := by exact_mod_cast hj
  have e : (((a0 n - 1 + j : ℕ) : ℝ) + 1) = a0 n + j := by
    rw [Nat.cast_add, Nat.cast_sub b3]; push_cast; ring
  have u1 : el n - 1 ≤ ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) := by
    rw [e]; have : 0 ≤ ss n * (j:ℝ) := by positivity
    nlinarith
  have u2 : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ el n + 1 := by
    rw [e]; nlinarith
  refine ⟨?_, ?_, u1, u2⟩
  · have : ss n * (((a0 n - 1 + j : ℕ) : ℝ) + 1) ≤ ss n * n := by linarith [U_ge hn]
    have := le_of_mul_le_mul_left this hs
    have h3 : (((a0 n - 1 + j : ℕ) : ℝ)) + 1 ≤ n := this
    have : a0 n - 1 + j + 1 ≤ n := by exact_mod_cast h3
    omega
  · exact r_ge _ (abs_le.2 ⟨by linarith, by linarith⟩)

omit hn in
noncomputable def Wn (n : ℕ) : Finset ℕ := (range (mm n)).map ⟨fun j => a0 n - 1 + j, fun a b h => by simpa using h⟩

lemma Φ_win (θ : ℝ) : ‖Φ n θ‖ ≤ Real.exp (-(19/100 * ∑ j ∈ range (mm n), (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)))) := by
  have h := Φ_bound n (Wn n) (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact mem_range.2 (win hn j (mem_range.1 hj)).1) (fun i hi => by
      obtain ⟨j, hj, rfl⟩ := mem_map.1 hi
      exact (win hn j (mem_range.1 hj)).2.1) θ
  unfold Wn at h
  rw [sum_map] at h
  exact h

omit hn in
lemma one_sub_cos (x : ℝ) (hx : |x| ≤ π) : x ^ 2 / 5 ≤ 1 - Real.cos x := by
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hp := Real.pi_pos
  have hp2 := Real.pi_lt_d2
  have : (1:ℝ)/5 ≤ 2 / π ^ 2 := by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  nlinarith [sq_nonneg x]

lemma nearB (θ : ℝ) (hθ : |θ| ≤ 2 * ss n / (el n + 1)) : ‖Φ n θ‖ ≤ Real.exp (-(1/500 * (θ / τ n) ^ 2)) := by
  have hs := s_pos hn
  have hl := hn.l2
  have hτ := tau_pos hn
  refine (Φ_win hn θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  have hterm : ∀ j ∈ range (mm n), ((el n - 1) / ss n * θ) ^ 2 / 5 ≤ 1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ) := by
    intro j hj
    obtain ⟨_, _, u1, u2⟩ := win hn j (mem_range.1 hj)
    set y := (((a0 n - 1 + j : ℕ) : ℝ) + 1) with hy
    have hy0 : 0 < y := by positivity
    have y1 : (el n - 1) / ss n ≤ y := by rw [div_le_iff₀ hs]; linarith
    have y2 : y ≤ (el n + 1) / ss n := by rw [le_div_iff₀ hs]; linarith
    have hx : |y * θ| ≤ π := by
      rw [abs_mul, abs_of_pos hy0]
      calc y * |θ| ≤ (el n + 1) / ss n * (2 * ss n / (el n + 1)) := mul_le_mul y2 hθ (abs_nonneg _) (by positivity)
        _ = 2 := by have : el n + 1 ≠ 0 := by linarith
                    field_simp
        _ ≤ π := by linarith [Real.pi_gt_three]
    refine le_trans ?_ (one_sub_cos _ hx)
    have : ((el n - 1) / ss n) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (div_nonneg (by linarith) hs.le) y1 2
    rw [mul_pow, mul_pow]
    have := mul_le_mul_of_nonneg_right this (sq_nonneg θ)
    linarith
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hmain : 1/500 * (θ / τ n) ^ 2 ≤ 19/100 * ((mm n : ℝ) * (((el n - 1) / ss n * θ) ^ 2 / 5)) := by
    have e : (θ / τ n) ^ 2 = 2 * LL n * θ ^ 2 / ss n ^ 3 := by
      rw [div_pow, tau_sq hn]; have := (L_bd hn).2.2.1; field_simp
    rw [e]
    have l1 : 2 * LL n ≤ 8 * (el n - 1) ^ 2 := by nlinarith [(L_bd hn).2.1]
    calc 1/500 * (2 * LL n * θ ^ 2 / ss n ^ 3) ≤ 1/500 * (8 * (el n - 1) ^ 2 * θ ^ 2 / ss n ^ 3) := by gcongr
      _ ≤ 19/100 * (1 / (2 * ss n) * (((el n - 1) / ss n * θ) ^ 2 / 5)) := by
          have e2 : 19/100 * (1 / (2 * ss n) * (((el n - 1) / ss n * θ) ^ 2 / 5)) = 19/1000 * ((el n - 1) ^ 2 * θ ^ 2 / ss n ^ 3) := by
            field_simp; ring
          have e3 : 1/500 * (8 * (el n - 1) ^ 2 * θ ^ 2 / ss n ^ 3) = 16/1000 * ((el n - 1) ^ 2 * θ ^ 2 / ss n ^ 3) := by
            ring
          rw [e2, e3]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ _ := by gcongr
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

lemma farB' (θ : ℝ) (h0 : 2 * ss n / (el n + 1) ≤ θ) (hpi : θ ≤ π) :
    ‖Φ n θ‖ ≤ Real.exp (-(1 / (4000 * ss n * (el n + 1) ^ 2))) := by
  have hs := s_pos hn
  have hl := hn.l2
  have hθ : 0 < θ := lt_of_lt_of_le (by positivity) h0
  refine (Φ_win hn θ).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
  obtain ⟨m1, m2, m3⟩ := mm_bd hn
  set m := mm n with hm
  have hm4 : (4:ℝ) ≤ m := by exact_mod_cast m3
  have key : (m:ℝ) / (360 * (el n + 1) ^ 2) ≤ ∑ j ∈ range m, (1 - Real.cos ((((a0 n - 1 + j : ℕ) : ℝ) + 1) * θ)) := by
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
      have hmt : 1 / (el n + 1) ≤ m * θ := by
        calc 1 / (el n + 1) = 1 / (2 * ss n) * (2 * ss n / (el n + 1)) := by field_simp
          _ ≤ m * θ := mul_le_mul m1 h0 (by positivity) (by positivity)
      have hh : 1 / (3 * (el n + 1)) ≤ ((m/2 : ℕ) : ℝ) * θ := by
        calc 1 / (3 * (el n + 1)) = 1 / (el n + 1) / 3 := by field_simp
          _ ≤ m * θ / 3 := by linarith
          _ = m / 3 * θ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right e1 hθ.le
      have hsq : (1 / (3 * (el n + 1))) ^ 2 ≤ (((m/2 : ℕ) : ℝ) * θ) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
      have : (1 / (3 * (el n + 1))) ^ 2 / 5 / 4 ≤ (1 - Real.cos (((m/2 : ℕ) : ℝ) * θ)) / 4 := by linarith
      calc (m:ℝ) / (360 * (el n + 1) ^ 2) = (m:ℝ)/2 * ((1 / (3 * (el n + 1))) ^ 2 / 5 / 4) := by field_simp; norm_num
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
      calc (m:ℝ) / (360 * (el n + 1) ^ 2) ≤ (m:ℝ) / 40 := by
            refine div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_
            nlinarith
        _ = (m:ℝ)/4 * (1/10) := by ring
        _ ≤ _ := mul_le_mul c4 c5 (by norm_num) (by linarith)
  have h2 : 1 / (2 * ss n) / (360 * (el n + 1) ^ 2) ≤ (m:ℝ) / (360 * (el n + 1) ^ 2) := by gcongr
  have h3 : 1 / (4000 * ss n * (el n + 1) ^ 2) ≤ 19/100 * (1 / (2 * ss n) / (360 * (el n + 1) ^ 2)) := by
    have e : 19/100 * (1 / (2 * ss n) / (360 * (el n + 1) ^ 2)) = 19/72000 * (1 / (ss n * (el n + 1) ^ 2)) := by field_simp; norm_num
    have e' : 1 / (4000 * ss n * (el n + 1) ^ 2) = 1/4000 * (1 / (ss n * (el n + 1) ^ 2)) := by field_simp
    rw [e, e']
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

omit hn in
lemma Φ_neg (n : ℕ) (θ : ℝ) : ‖Φ n (-θ)‖ = ‖Φ n θ‖ := by
  have : Φ n (-θ) = (starRingEnd ℂ) (Φ n θ) := by
    unfold Φ
    rw [map_prod]
    refine prod_congr rfl fun i _ => ?_
    rw [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 4; push_cast; ring
  rw [this, Complex.norm_conj]

lemma farB (θ : ℝ) (h0 : 2 * ss n / (el n + 1) ≤ |θ|) (hpi : |θ| ≤ π) :
    ‖Φ n θ‖ ≤ Real.exp (-(1 / (4000 * ss n * (el n + 1) ^ 2))) := by
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at h0 hpi; exact farB' hn θ h0 hpi
  · rw [abs_of_nonpos h] at h0 hpi
    rw [← Φ_neg]; exact farB' hn (-θ) h0 hpi

lemma Ψ_norm (t : ℝ) : ‖Ψ n t‖ = ‖Φ n (τ n * t)‖ := by
  unfold Ψ
  rw [norm_mul, ← mul_neg, ← Complex.ofReal_neg, Complex.norm_exp_I_mul_ofReal, mul_one]

end good2

lemma far_small : ∀ᶠ n : ℕ in atTop, (1 + (π / τ n) ^ 2) * Real.exp (-(1 / (4000 * ss n * (el n + 1) ^ 2))) ≤ 1 := by
  -- exponent dominates
  have h1 := (log_pow_small 12).eventually (gt_mem_nhds (show (0:ℝ) < 1 / 8 ^ 4 by positivity))
  have hx : Tendsto (fun n : ℕ => (n:ℝ) ^ (1/4 : ℝ) / 4000) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have h2 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp hx).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (30 * 4000 ^ 8) ^ 1 by positivity))
  filter_upwards [good_ev, h1, h2] with n hn a1 a2
  have hs := s_pos hn
  have hl := hn.l2
  have h0 := n_pos hn
  have hτ := tau_pos hn
  simp only [Function.comp, pow_one] at a2
  set x := (n:ℝ) ^ (1/4 : ℝ) with hxd
  have hx4 : x ^ 4 = n := by
    rw [hxd, ← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num
  have hx0 : 0 < x := Real.rpow_pos_of_pos h0 _
  have hx8 : x ^ 8 = (n:ℝ) ^ 2 := by rw [← hx4]; ring
  -- s (l+1)^2 x ≤ 1
  have c1 : el n ^ 3 * 8 ≤ x := by
    have : (el n ^ 3 * 8) ^ 4 ≤ x ^ 4 := by
      rw [hx4]
      rw [div_lt_iff₀ h0] at a1
      have : (el n ^ 3 * 8) ^ 4 = Real.log n ^ 12 * 8 ^ 4 := by unfold el; ring
      rw [this]
      have e : 1 / (8:ℝ) ^ 4 * n * 8 ^ 4 = n := by field_simp
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num) hx0.le this
  have c2 : ss n * x ^ 2 ≤ el n := by
    refine le_of_sq_le_sq ?_ (by linarith)
    calc (ss n * x ^ 2) ^ 2 = ss n ^ 2 * x ^ 4 := by ring
      _ = LL n := by rw [hx4, s_sq_n hn]
      _ ≤ el n ^ 2 := (L_bd hn).2.1
  have c3 : ss n * (el n + 1) ^ 2 * x ≤ 1 := by
    have e1 : (el n + 1) ^ 2 ≤ 4 * el n ^ 2 := by nlinarith
    have e2 : ss n * (el n + 1) ^ 2 * x * x ≤ 1 * x := by
      calc ss n * (el n + 1) ^ 2 * x * x = (ss n * x ^ 2) * (el n + 1) ^ 2 := by ring
        _ ≤ el n * (4 * el n ^ 2) := mul_le_mul c2 e1 (by positivity) (by linarith)
        _ = el n ^ 3 * 4 := by ring
        _ ≤ 1 * x := by have : 0 ≤ el n ^ 3 := by positivity
                        linarith
    exact le_of_mul_le_mul_right e2 hx0
  have c4 : Real.exp (-(1 / (4000 * ss n * (el n + 1) ^ 2))) ≤ Real.exp (-(x / 4000)) := by
    apply Real.exp_le_exp.2
    rw [neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  -- tau
  have c5 : (π / τ n) ^ 2 ≤ 20 * (n:ℝ) ^ 2 := by
    rw [div_pow, tau_sq hn, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    have hp : π ^ 2 ≤ 10 := by have := Real.pi_lt_d2; have := Real.pi_pos; nlinarith
    have hL := (L_bd hn).2.2.1
    have h3 : LL n ≤ n * n * ss n ^ 3 := by
      have e : n * n * ss n ^ 3 = LL n * (ss n * n) := by rw [← s_sq_n hn]; ring
      rw [e]
      exact le_mul_of_one_le_right hL.le (U_one hn)
    calc π ^ 2 * (2 * LL n) ≤ 10 * (2 * LL n) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ ≤ 20 * (n:ℝ) ^ 2 * ss n ^ 3 := by nlinarith
  have c6 : (x / 4000) ^ 8 * Real.exp (-(x/4000)) < 1 / (30 * 4000 ^ 8) := a2
  rw [div_pow, hx8, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at c6
  have hn1 : (1:ℝ) ≤ (n:ℝ) ^ 2 := by
    have : (1:ℝ) ≤ n := by have := hn.ln; nlinarith
    exact one_le_pow₀ this
  calc (1 + (π / τ n) ^ 2) * Real.exp (-(1 / (4000 * ss n * (el n + 1) ^ 2))) ≤ (30 * (n:ℝ) ^ 2) * Real.exp (-(x / 4000)) :=
        mul_le_mul (by linarith) c4 (Real.exp_pos _).le (by positivity)
    _ = 30 * ((n:ℝ) ^ 2 * Real.exp (-(x / 4000))) := by ring
    _ ≤ 30 * (1 / (30 * 4000 ^ 8) * 4000 ^ 8) := by linarith
    _ = 1 := by norm_num

/-! ### dominated convergence -/

noncomputable def Kk (n : ℕ) (t : ℝ) : ℂ := Set.indicator (Set.Ioc (-(π / τ n)) (π / τ n)) (Ψ n) t

lemma tau_tendsto : Tendsto (fun n => π / τ n) atTop atTop := by
  have hp := Real.pi_pos
  have h1 : Tendsto τ atTop (𝓝 0) := by
    refine of_sq_le _ 1 ?_
    filter_upwards [good_ev] with n hn
    have hs := s_pos hn
    have h6 := s_le hn
    rw [tau_sq hn, one_mul]
    rw [div_le_iff₀ (by linarith [(L_bd hn).2.2.1])]
    have := (L_bd hn).2.2.2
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

lemma Kk_bound : ∀ᶠ n : ℕ in atTop, ∀ t, ‖Kk n t‖ ≤ Real.exp (-(1/500) * t ^ 2) + (1 + t ^ 2)⁻¹ := by
  filter_upwards [good_ev, far_small] with n hn hf t
  have hτ := tau_pos hn
  have hs := s_pos hn
  have hl := hn.l2
  unfold Kk
  by_cases ht : t ∈ Set.Ioc (-(π / τ n)) (π / τ n)
  · rw [Set.indicator_of_mem ht, Ψ_norm hn]
    have ht' : |t| ≤ π / τ n := abs_le.2 ⟨ht.1.le, ht.2⟩
    by_cases hc : |τ n * t| ≤ 2 * ss n / (el n + 1)
    · have h := nearB hn _ hc
      rw [mul_div_cancel_left₀ _ hτ.ne'] at h
      rw [neg_mul]
      have : 0 ≤ (1 + t ^ 2)⁻¹ := by positivity
      linarith
    · have hpi : |τ n * t| ≤ π := by
        rw [abs_mul, abs_of_pos hτ]
        rwa [le_div_iff₀ hτ, mul_comm] at ht'
      have h := farB hn _ (not_le.1 hc).le hpi
      have h2 : Real.exp (-(1 / (4000 * ss n * (el n + 1) ^ 2))) ≤ (1 + t ^ 2)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        have : t ^ 2 ≤ (π / τ n) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht' 2
        have := Real.exp_pos (-(1 / (4000 * ss n * (el n + 1) ^ 2)))
        nlinarith
      have := Real.exp_pos (-(1/500) * t ^ 2)
      linarith
  · rw [Set.indicator_of_notMem ht, norm_zero]; positivity

lemma Kk_int : Tendsto (fun n => ∫ t, Kk n t) atTop (𝓝 ((Real.sqrt (2 * π) : ℝ) : ℂ)) := by
  have hlim : ∫ t : ℝ, Real.exp (-(1/2) * t ^ 2) = Real.sqrt (2 * π) := by
    rw [integral_gaussian]; congr 1; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence (fun t => Real.exp (-(1/500) * t ^ 2) + (1 + t ^ 2)⁻¹) ?_ ?_ ?_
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

open OMA.S_oeis_a291698

noncomputable def pol (n : ℕ) : Polynomial ℕ := ∏ k ∈ Finset.Icc 1 n, (1 + (n : Polynomial ℕ) * Polynomial.X ^ k)

lemma ev_pol {n : ℕ} (hn : Good n) (θ : ℝ) : ev (pol n) (Complex.exp (-(ss n) + Complex.I * θ)) = (Real.exp (lZ n) : ℝ) * Φ n θ := by
  have hI : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by ext x; simp
  unfold ev pol lZ Φ
  rw [hI, prod_Ico_eq_prod_range, Polynomial.eval₂_finset_prod, Nat.add_sub_cancel, Real.exp_sum, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_natCast, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hw : Real.exp (g (ss n * (i + 1) - el n)) = 1 + Real.exp (-(ss n * (i + 1) - el n)) := by
    unfold g; rw [Real.exp_log (by positivity)]
  set w := Real.exp (-(ss n * (i + 1) - el n)) with hwd
  have hw0 : 0 < w := Real.exp_pos _
  have hp : pk n i = w / (1 + w) := by
    unfold pk P
    have : Real.exp (ss n * (i + 1) - el n) = w⁻¹ := by rw [hwd, ← Real.exp_neg, neg_neg]
    rw [this]; field_simp; ring
  have hpc : ((1 + w : ℝ) : ℂ) * (pk n i : ℂ) = (w : ℂ) := by
    rw [← Complex.ofReal_mul, hp]; congr 1; field_simp
  have hnw : (n : ℂ) * Complex.exp (-(ss n) + Complex.I * θ) ^ (1 + i) = (w:ℂ) * Complex.exp (Complex.I * (((i:ℝ) + 1) * θ : ℝ)) := by
    have : (n:ℂ) = ((Real.exp (el n) : ℝ) : ℂ) := by rw [exp_el hn]; simp
    rw [this, hwd, ← Complex.exp_nat_mul, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hnw, hw, mul_add, mul_one, ← mul_assoc, hpc]
  push_cast; ring

lemma main_id {n : ℕ} (hn : Good n) : 2 * π * ((a n : ℂ) * (Real.exp (-(ss n * n)) : ℝ)) =
    ((Real.exp (lZ n) * τ n : ℝ) : ℂ) * ∫ t, Kk n t := by
  have hτ := tau_pos hn
  have hp := Real.pi_pos
  have h := coeff_int (pol n) (ss n) n
  have ha : (pol n).coeff n = a n := rfl
  rw [ha] at h
  rw [← h]
  simp only [ev_pol hn, mul_assoc]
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

lemma main_re {n : ℕ} (hn : Good n) : 2 * π * ((a n : ℝ) * Real.exp (-(ss n * n))) =
    Real.exp (lZ n) * τ n * (∫ t, Kk n t).re := by
  have h := congrArg Complex.re (main_id hn)
  rw [Complex.re_ofReal_mul] at h
  rw [← h]
  have : (2 * (π:ℂ) * ((a n : ℂ) * (Real.exp (-(ss n * n)) : ℝ))) = ((2 * π * ((a n : ℝ) * Real.exp (-(ss n * n))) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]

lemma tau_val {n : ℕ} (hn : Good n) : τ n * (2 * (n:ℝ)) ^ ((5:ℝ)/4) / (2 * LL n) ^ ((1:ℝ)/4) = Real.sqrt 2 * Real.sqrt n := by
  have h0 := n_pos hn
  have hL := (L_bd hn).2.2.1
  have hτ := tau_pos hn
  have hs := s_pos hn
  have e1 : ((2 * (n:ℝ)) ^ ((5:ℝ)/4)) ^ 4 = (2 * n) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e2 : ((2 * LL n) ^ ((1:ℝ)/4)) ^ 4 = 2 * LL n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have e3 : (Real.sqrt 2 * Real.sqrt n) ^ 4 = 4 * (n:ℝ) ^ 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]; ring
  have e4 : τ n ^ 4 = LL n / (4 * (n:ℝ) ^ 3) := by
    have : τ n ^ 4 = (ss n ^ 2) ^ 3 / (2 * LL n) ^ 2 := by
      rw [show τ n ^ 4 = (τ n ^ 2) ^ 2 by ring, tau_sq hn]; field_simp
    rw [this, s_sq hn]; field_simp; norm_num
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : (4:ℕ) ≠ 0)).1 ?_
  rw [div_pow, mul_pow, e1, e2, e3, e4]
  field_simp
  norm_num

end QDist

open QDist Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a291698.main := by
  have hp := Real.pi_pos
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hE : Tendsto (fun n : ℕ => lZ n - (ss n * n - Real.log (1 + n) / 2)) atTop (𝓝 0) := by
      have h := s_tendsto.const_mul 4
      rw [mul_zero] at h
      exact squeeze_zero_norm' (good_ev.mono fun n hn => lZ_bd hn) h
    have hI : Tendsto (fun n => (∫ t, Kk n t).re) atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
      have := (Complex.continuous_re.tendsto _).comp Kk_int
      rwa [Complex.ofReal_re] at this
    have hr : Tendsto (fun n : ℕ => Real.sqrt ((n:ℝ) / (n + 1))) atTop (𝓝 1) := by
      have := (Real.continuous_sqrt.tendsto 1).comp (tendsto_natCast_div_add_atTop (1:ℝ))
      rwa [Real.sqrt_one] at this
    have h := (((hE.rexp).mul hr).mul (hI.mul_const (Real.sqrt 2 * Real.sqrt Real.pi / (2 * Real.pi))))
    have hc : Real.exp 0 * 1 * (Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * Real.sqrt Real.pi / (2 * Real.pi))) = 1 := by
      rw [← Real.sqrt_mul (by norm_num), ← mul_div_assoc, Real.mul_self_sqrt (by positivity), Real.exp_zero, div_self (by positivity)]; norm_num
    rw [hc] at h
    refine h.congr' ?_
    filter_upwards [good_ev] with n hn
    have h0 := n_pos hn
    have hL := (L_bd hn).2.2.1
    simp only [Pi.div_apply]
    have hm := main_re hn
    have e1 : Real.log (n : ℝ) ^ 2 + Real.pi ^ 2 / 3 = 2 * LL n := by unfold LL el κ; ring
    have e2 : Real.sqrt (2 * (2 * LL n) * n) = 2 * (ss n * n) := by
      rw [show 2 * (2 * LL n) * (n:ℝ) = (2 * (ss n * n)) ^ 2 by rw [mul_pow, U_sq hn]; ring]
      exact Real.sqrt_sq (by have := s_pos hn; positivity)
    rw [e1, e2]
    have hv := tau_val hn
    set A5 := (2 * (n:ℝ)) ^ ((5:ℝ)/4) with hA5
    set A1 := (2 * LL n) ^ ((1:ℝ)/4) with hA1
    have p5 : 0 < A5 := Real.rpow_pos_of_pos (by positivity) _
    have p1 : 0 < A1 := Real.rpow_pos_of_pos (by positivity) _
    have ha : (OMA.S_oeis_a291698.a n : ℝ) = Real.exp (lZ n) * τ n * (∫ t, Kk n t).re * Real.exp (ss n * n) / (2 * Real.pi) := by
      rw [eq_div_iff (by positivity), ← hm, Real.exp_neg]
      have := Real.exp_pos (ss n * n)
      field_simp
    have hsq : Real.sqrt ((n:ℝ) / (n + 1)) = Real.sqrt n * Real.exp (-(Real.log (1 + n) / 2)) := by
      rw [Real.sqrt_div h0.le, div_eq_mul_inv]
      congr 1
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]
      congr 1; rw [add_comm (n:ℝ) 1]; ring
    have hexp : Real.exp (lZ n - (ss n * n - Real.log (1 + n) / 2)) * Real.exp (-(Real.log (1 + n) / 2)) * Real.exp (2 * (ss n * n)) =
        Real.exp (lZ n) * Real.exp (ss n * n) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have htau : τ n * A5 = Real.sqrt 2 * Real.sqrt n * A1 := by rw [← hv]; field_simp
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 hp).ne'
    rw [ha, hsq]
    rw [eq_div_iff (by have := Real.exp_pos (2 * (ss n * n)); positivity)]
    set II := (∫ t, Kk n t).re with hII
    have hl : Real.exp (lZ n - (ss n * n - Real.log (1 + n) / 2)) * (Real.sqrt n * Real.exp (-(Real.log (1 + n) / 2))) *
        (II * (Real.sqrt 2 * Real.sqrt Real.pi / (2 * Real.pi))) *
        (Real.exp (2 * (ss n * n)) * A1 / (Real.sqrt Real.pi * A5)) =
        (Real.exp (lZ n - (ss n * n - Real.log (1 + n) / 2)) * Real.exp (-(Real.log (1 + n) / 2)) * Real.exp (2 * (ss n * n))) *
        (Real.sqrt 2 * Real.sqrt n * A1) / A5 * II / (2 * Real.pi) := by
      field_simp
    rw [hl, hexp, ← htau]
    field_simp
  · filter_upwards [good_ev] with n hn
    have h0 := n_pos hn
    have hL := (L_bd hn).2.2.1
    have e1 : Real.log (n : ℝ) ^ 2 + Real.pi ^ 2 / 3 = 2 * LL n := by unfold LL el κ; ring
    rw [e1]
    have p5 : 0 < (2 * (n:ℝ)) ^ ((5:ℝ)/4) := Real.rpow_pos_of_pos (by positivity) _
    have p1 : 0 < (2 * LL n) ^ ((1:ℝ)/4) := Real.rpow_pos_of_pos (by positivity) _
    have := Real.exp_pos (Real.sqrt (2 * (2 * LL n) * n))
    positivity
