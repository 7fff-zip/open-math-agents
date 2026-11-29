import OMAStatements.S_mo_451831

namespace OMA.P_mo_451831

open OMA.S_mo_451831 Filter Topology

/-! ## Section 1: Elementary log and constant bounds -/

private lemma hasDerivAt_log_one_add_div_one_sub {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (2 / (1 - x ^ 2)) x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have hd1 : HasDerivAt (fun t : ℝ => 1 + t) 1 x :=
    ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
  have hdiv : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    hd1.div hd2 (ne_of_gt h2)
  have hlog := hdiv.log (ne_of_gt (div_pos h1 h2))
  refine hlog.congr_deriv ?_
  have h1ne : 1 + x ≠ 0 := ne_of_gt h1
  have h2ne : 1 - x ≠ 0 := ne_of_gt h2
  have hsq : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

private lemma log_div_ge_poly {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11) ≤
      Real.log ((1 + x) / (1 - x)) := by
  let f : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) -
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / 11)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (2 * t ^ 12 / (1 - t ^ 2)) t := by
    intro t ht
    have ht0 : -1 < t := by linarith [ht.1]
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have hlog := hasDerivAt_log_one_add_div_one_sub ht0 ht1
    have hp1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) ((3 * t ^ 2) / 3) t := by
      simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have hp5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) ((5 * t ^ 4) / 5) t := by
      simpa using (hasDerivAt_pow 5 t).div_const (5 : ℝ)
    have hp7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) ((7 * t ^ 6) / 7) t := by
      simpa using (hasDerivAt_pow 7 t).div_const (7 : ℝ)
    have hp9 : HasDerivAt (fun s : ℝ => s ^ 9 / 9) ((9 * t ^ 8) / 9) t := by
      simpa using (hasDerivAt_pow 9 t).div_const (9 : ℝ)
    have hp11 : HasDerivAt (fun s : ℝ => s ^ 11 / 11) ((11 * t ^ 10) / 11) t := by
      simpa using (hasDerivAt_pow 11 t).div_const (11 : ℝ)
    have hpoly := (((((hp1.add hp3).add hp5).add hp7).add hp9).add hp11).const_mul (2 : ℝ)
    refine (hlog.sub hpoly).congr_deriv ?_
    have hne : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Set.Icc 0 x := interior_subset ht
      rw [(hf_deriv t htm).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [htm.1, lt_of_le_of_lt htm.2 hx1]
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [h0] at hle
  dsimp only [f] at hle
  linarith

private lemma log_div_le_poly {x M : ℝ} (hx0 : 0 ≤ x) (hM : M < 1) (hxM : x ^ 2 ≤ M) :
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / (11 * (1 - M))) := by
  have hx1 : x < 1 := by nlinarith
  let f : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9 + t ^ 11 / (11 * (1 - M))) -
      Real.log ((1 + t) / (1 - t))
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt f (2 * t ^ 10 * (1 / (1 - M) - 1 / (1 - t ^ 2))) t := by
    intro t ht
    have ht0 : -1 < t := by linarith [ht.1]
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hx1
    have hlog := hasDerivAt_log_one_add_div_one_sub ht0 ht1
    have hp1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hp3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) ((3 * t ^ 2) / 3) t := by
      simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have hp5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) ((5 * t ^ 4) / 5) t := by
      simpa using (hasDerivAt_pow 5 t).div_const (5 : ℝ)
    have hp7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) ((7 * t ^ 6) / 7) t := by
      simpa using (hasDerivAt_pow 7 t).div_const (7 : ℝ)
    have hp9 : HasDerivAt (fun s : ℝ => s ^ 9 / 9) ((9 * t ^ 8) / 9) t := by
      simpa using (hasDerivAt_pow 9 t).div_const (9 : ℝ)
    have hp11 : HasDerivAt (fun s : ℝ => s ^ 11 / (11 * (1 - M)))
        ((11 * t ^ 10) / (11 * (1 - M))) t := by
      simpa using (hasDerivAt_pow 11 t).div_const (11 * (1 - M))
    have hpoly := (((((hp1.add hp3).add hp5).add hp7).add hp9).add hp11).const_mul (2 : ℝ)
    refine (hpoly.sub hlog).congr_deriv ?_
    have hne1 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
    have hne2 : 1 - M ≠ 0 := by linarith
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Set.Icc 0 x := interior_subset ht
      rw [(hf_deriv t htm).deriv]
      have htM : t ^ 2 ≤ M := by nlinarith [htm.1, htm.2]
      have h1 : 0 < 1 - M := by linarith
      have h2 : 0 < 1 - t ^ 2 := by linarith
      have hdiff : 0 ≤ 1 / (1 - M) - 1 / (1 - t ^ 2) := by
        rw [sub_nonneg, one_div_le_one_div h2 h1]
        linarith
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  rw [h0] at hle
  dsimp only [f] at hle
  linarith

private lemma c_bounds : (156 : ℝ) / 100 ≤ c ∧ c ≤ (157 : ℝ) / 100 := by
  set x : ℝ := 1 / Real.sqrt 3
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hx_sq : x ^ 2 = 1 / 3 := by
    unfold x
    rw [div_pow, one_pow, hs3_sq]
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x < 1 := by nlinarith
  have hratio : (1 + x) / (1 - x) = 2 + Real.sqrt 3 := by
    have hne : 1 - x ≠ 0 := by linarith
    have hsne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
    unfold x at hne ⊢
    rw [div_eq_iff hne]
    have h1 : (2 + Real.sqrt 3) * (1 - 1 / Real.sqrt 3) =
        1 + 1 / Real.sqrt 3 + (Real.sqrt 3 ^ 2 - 3) / Real.sqrt 3 := by
      field_simp; ring
    rw [h1, hs3_sq]; ring
  have hlo := log_div_ge_poly hx0 hx1
  have hhi := log_div_le_poly hx0 (M := 1 / 3) (by norm_num) (le_of_eq hx_sq)
  rw [hratio] at hlo hhi
  have hmul_lo := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ 2 * Real.sqrt 3 by positivity)
  have hmul_hi := mul_le_mul_of_nonneg_left hhi (show (0 : ℝ) ≤ 2 * Real.sqrt 3 by positivity)
  have hxs3 : Real.sqrt 3 * x = 1 := by
    unfold x
    field_simp
  have hx3 : x ^ 3 = x * (1 / 3) := by
    calc x ^ 3 = x * x ^ 2 := by ring
      _ = x * (1 / 3) := by rw [hx_sq]
  have hx5 : x ^ 5 = x * (1 / 3) ^ 2 := by
    calc x ^ 5 = x * (x ^ 2) ^ 2 := by ring
      _ = x * (1 / 3) ^ 2 := by rw [hx_sq]
  have hx7 : x ^ 7 = x * (1 / 3) ^ 3 := by
    calc x ^ 7 = x * (x ^ 2) ^ 3 := by ring
      _ = x * (1 / 3) ^ 3 := by rw [hx_sq]
  have hx9 : x ^ 9 = x * (1 / 3) ^ 4 := by
    calc x ^ 9 = x * (x ^ 2) ^ 4 := by ring
      _ = x * (1 / 3) ^ 4 := by rw [hx_sq]
  have hx11 : x ^ 11 = x * (1 / 3) ^ 5 := by
    calc x ^ 11 = x * (x ^ 2) ^ 5 := by ring
      _ = x * (1 / 3) ^ 5 := by rw [hx_sq]
  have hpoly_lo :
      2 * Real.sqrt 3 * (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 + x ^ 11 / 11)) =
        4 * (1 + (1 / 3) / 3 + (1 / 3) ^ 2 / 5 + (1 / 3) ^ 3 / 7 + (1 / 3) ^ 4 / 9 +
          (1 / 3) ^ 5 / 11) := by
    rw [hx3, hx5, hx7, hx9, hx11]
    linear_combination 4 * (1 + (1 / 3) / 3 + (1 / 3) ^ 2 / 5 + (1 / 3) ^ 3 / 7 +
      (1 / 3) ^ 4 / 9 + (1 / 3) ^ 5 / 11) * hxs3
  have hpoly_hi :
      2 * Real.sqrt 3 *
          (2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / 7 + x ^ 9 / 9 +
            x ^ 11 / (11 * (1 - 1 / 3)))) =
        4 * (1 + (1 / 3) / 3 + (1 / 3) ^ 2 / 5 + (1 / 3) ^ 3 / 7 + (1 / 3) ^ 4 / 9 +
          (1 / 3) ^ 5 / (11 * (1 - 1 / 3))) := by
    rw [hx3, hx5, hx7, hx9, hx11]
    linear_combination 4 * (1 + (1 / 3) / 3 + (1 / 3) ^ 2 / 5 + (1 / 3) ^ 3 / 7 +
      (1 / 3) ^ 4 / 9 + (1 / 3) ^ 5 / (11 * (1 - 1 / 3))) * hxs3
  rw [hpoly_lo] at hmul_lo
  rw [hpoly_hi] at hmul_hi
  unfold c
  constructor <;> linarith

private lemma log_two_bounds : (693 : ℝ) / 1000 ≤ Real.log 2 ∧ Real.log 2 ≤ (694 : ℝ) / 1000 := by
  have hlo := log_div_ge_poly (x := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  have hhi := log_div_le_poly (x := (1 : ℝ) / 3) (M := (1 : ℝ) / 9) (by norm_num) (by norm_num) (by norm_num)
  have h2 : (1 + (1 : ℝ) / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [h2] at hlo hhi
  constructor <;> linarith

private lemma log_six_bounds : (179 : ℝ) / 100 ≤ Real.log 6 ∧ Real.log 6 ≤ (180 : ℝ) / 100 := by
  have hlo := log_div_ge_poly (x := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hhi := log_div_le_poly (x := (1 : ℝ) / 2) (M := (1 : ℝ) / 4) (by norm_num) (by norm_num) (by norm_num)
  have h3 : (1 + (1 : ℝ) / 2) / (1 - 1 / 2) = 3 := by norm_num
  rw [h3] at hlo hhi
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have ⟨h2lo, h2hi⟩ := log_two_bounds
  rw [h6]
  constructor <;> linarith

private lemma log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 / 3 - Real.log (1 + t)
  have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (t ^ 3 / (1 + t)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) ((2 * t) / 2) t := by
      simpa using (hasDerivAt_pow 2 t).div_const (2 : ℝ)
    have hd3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) ((3 * t ^ 2) / 3) t := by
      simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have h1add : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
      h1add.log (ne_of_gt ht1)
    refine (((hd1.sub hd2).add hd3).sub hlog).congr_deriv ?_
    have hne : 1 + t ≠ 0 := ne_of_gt ht1
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm : t ∈ Set.Icc 0 u := interior_subset ht
      rw [(hf_deriv t htm).deriv]
      have hden : 0 < 1 + t := by linarith [htm.1]
      have ht0 : 0 ≤ t := htm.1
      positivity
  have h0 : f 0 = 0 := by simp [f]
  have hle : f 0 ≤ f u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
  rw [h0] at hle
  dsimp only [f] at hle
  linarith

/-! ## Section 2: Case 1 (`1/6 ≤ p ≤ 1/3`, all `t ∈ ℝ`) -/

private lemma hasSum_real_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma tendsto_cosh_series (t : ℝ) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, t ^ (2 * k) / ((2 * k).factorial : ℝ))
      atTop (𝓝 (Real.cosh t)) := by
  have h1 := hasSum_real_exp t
  have h2 := hasSum_real_exp (-t)
  have hsum : HasSum (fun n : ℕ => (t ^ n + (-t) ^ n) / (2 * (n.factorial : ℝ))) (Real.cosh t) := by
    rw [Real.cosh_eq]
    have ha := (h1.add h2).div_const (2 : ℝ)
    have hfun : (fun n : ℕ => (t ^ n + (-t) ^ n) / (2 * (n.factorial : ℝ))) =
        (fun n : ℕ => (t ^ n / (n.factorial : ℝ) + (-t) ^ n / (n.factorial : ℝ)) / 2) :=
      funext fun n => by ring
    rw [hfun]
    exact ha
  have htend := hsum.tendsto_sum_nat
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) tendsto_id
  have hcomp := htend.comp h2N
  have hpart : ∀ N : ℕ,
      (∑ n ∈ Finset.range (2 * N), (t ^ n + (-t) ^ n) / (2 * (n.factorial : ℝ))) =
        ∑ k ∈ Finset.range N, t ^ (2 * k) / ((2 * k).factorial : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih]
      have heven : (-t) ^ (2 * N) = t ^ (2 * N) := by rw [pow_mul, neg_sq, ← pow_mul]
      have hodd : (-t) ^ (2 * N + 1) = -(t ^ (2 * N + 1)) := by
        rw [pow_succ, pow_mul, neg_sq, ← pow_mul]; ring
      rw [heven, hodd]
      ring
  simpa [Function.comp_def, hpart] using hcomp

private lemma exp_case1_bound {p : ℝ} (hp1 : 1 / 6 ≤ p) (hp2 : p ≤ 1 / 3) (t : ℝ) :
    1 - p + p * Real.cosh t ≤ Real.exp (((4 / 3) * p + 2 / 9) * t ^ 2 / 4) := by
  set a : ℝ := p / 3 + 1 / 18
  have ha_eq : ((4 / 3) * p + 2 / 9) * t ^ 2 / 4 = a * t ^ 2 := by unfold a; ring
  rw [ha_eq]
  have hfac : ∀ k : ℕ, 4 ≤ k →
      2 * (9 : ℝ) ^ (k - 1) * (k.factorial : ℝ) ≤ ((2 * k).factorial : ℝ) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk4 : k = 3
      · subst hk4; norm_num [Nat.factorial]
      · have hk4' : 4 ≤ k := by omega
        have hih := ih hk4'
        have hstep : 9 * ((k : ℝ) + 1) ≤ (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) := by
          have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4'
          nlinarith
        have hf : ((2 * (k + 1)).factorial : ℝ) =
            (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
          rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          push_cast; ring
        have hpow : (9 : ℝ) ^ (k + 1 - 1) = (9 : ℝ) ^ (k - 1) * 9 := by
          rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
        rw [hpow, Nat.factorial_succ, Nat.cast_mul, hf]
        push_cast
        have hpos1 : 0 ≤ 2 * (9 : ℝ) ^ (k - 1) * (k.factorial : ℝ) := by positivity
        nlinarith
  have hLHS : Tendsto
      (fun N : ℕ => 1 - p + p * ∑ k ∈ Finset.range N, t ^ (2 * k) / ((2 * k).factorial : ℝ))
      atTop (𝓝 (1 - p + p * Real.cosh t)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_cosh_series t))
  have hRHS : Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (a * t ^ 2) ^ k / (k.factorial : ℝ))
      atTop (𝓝 (Real.exp (a * t ^ 2))) :=
    (hasSum_real_exp (a * t ^ 2)).tendsto_sum_nat
  apply le_of_tendsto_of_tendsto hLHS hRHS
  filter_upwards [Filter.eventually_ge_atTop 5] with N hN
  have hrange : Finset.range N = Finset.range 5 ∪ Finset.Ico 5 N := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range 5) (Finset.Ico 5 N) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hrange, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add]
  have htail : p * ∑ k ∈ Finset.Ico 5 N, t ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
      ∑ k ∈ Finset.Ico 5 N, (a * t ^ 2) ^ k / (k.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have ha_p2 : p / 2 ≤ a := by unfold a; linarith
    have ha_9 : (1 : ℝ) / 9 ≤ a := by unfold a; linarith
    have ha_pow : p / 2 * (1 / 9 : ℝ) ^ (k - 1) ≤ a ^ k := by
      have hk1 : k = (k - 1) + 1 := by omega
      have h1 : (1 / 9 : ℝ) ^ (k - 1) ≤ a ^ (k - 1) :=
        pow_le_pow_left₀ (by norm_num) ha_9 (k - 1)
      have hpos : 0 ≤ (1 / 9 : ℝ) ^ (k - 1) := by positivity
      have hapos : 0 ≤ a := by linarith
      calc p / 2 * (1 / 9 : ℝ) ^ (k - 1)
          ≤ a * (1 / 9 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_right ha_p2 hpos
        _ ≤ a * a ^ (k - 1) := mul_le_mul_of_nonneg_left h1 hapos
        _ = a ^ k := by conv_rhs => rw [hk1, pow_succ']
    have hcoeff : p / ((2 * k).factorial : ℝ) ≤ a ^ k / (k.factorial : ℝ) := by
      have hd1 : 0 < ((2 * k).factorial : ℝ) := by positivity
      have hd2 : 0 < (k.factorial : ℝ) := by positivity
      have h9 : 0 < (9 : ℝ) ^ (k - 1) := by positivity
      rw [div_le_div_iff₀ hd1 hd2]
      have h1 : p * (k.factorial : ℝ) ≤ a ^ k * (2 * (9 : ℝ) ^ (k - 1) * (k.factorial : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_right ha_pow (show (0 : ℝ) ≤ 2 * (9 : ℝ) ^ (k - 1) * (k.factorial : ℝ) by positivity)
        have hsimpl : p / 2 * (1 / 9 : ℝ) ^ (k - 1) * (2 * (9 : ℝ) ^ (k - 1) * (k.factorial : ℝ)) =
            p * (k.factorial : ℝ) := by
          rw [one_div, inv_pow]
          have hne : (9 : ℝ) ^ (k - 1) ≠ 0 := ne_of_gt h9
          field_simp
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hfac k (by omega)) (show 0 ≤ a ^ k by positivity)
      linarith
    have hpow : t ^ (2 * k) = (t ^ 2) ^ k := by rw [← pow_mul]
    rw [hpow, mul_pow]
    have hre1 : p * ((t ^ 2) ^ k / ((2 * k).factorial : ℝ)) =
        (p / ((2 * k).factorial : ℝ)) * (t ^ 2) ^ k := by ring
    have hre2 : a ^ k * (t ^ 2) ^ k / (k.factorial : ℝ) =
        (a ^ k / (k.factorial : ℝ)) * (t ^ 2) ^ k := by ring
    rw [hre1, hre2]
    exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hhead : 1 - p + p * ∑ k ∈ Finset.range 5, t ^ (2 * k) / ((2 * k).factorial : ℝ) ≤
      ∑ k ∈ Finset.range 5, (a * t ^ 2) ^ k / (k.factorial : ℝ) := by
    set u : ℝ := t ^ 2
    set s : ℝ := 1 - 3 * p
    have hu : 0 ≤ u := sq_nonneg t
    have hs0 : 0 ≤ s := by unfold s; linarith
    have hs1 : s ≤ 1 / 2 := by unfold s; linarith
    have hp_s : p = (1 - s) / 3 := by unfold s; ring
    have ha_s : a = (3 - 2 * s) / 18 := by unfold a s; ring
    have ht4 : t ^ 4 = u ^ 2 := by unfold u; ring
    have ht6 : t ^ 6 = u ^ 3 := by unfold u; ring
    have ht8 : t ^ 8 = u ^ 4 := by unfold u; ring
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    rw [show t ^ 2 = u from rfl, ht4, ht6, ht8]
    set c1 : ℝ := a - p / 2
    set c2 : ℝ := a ^ 2 / 2 - p / 24
    set c3 : ℝ := a ^ 3 / 6 - p / 720
    set c4 : ℝ := a ^ 4 / 24 - p / 40320
    have hdiff :
        (1 + a * u + (a * u) ^ 2 / 2 + (a * u) ^ 3 / 6 + (a * u) ^ 4 / 24) -
          (1 - p + p * (1 + u / 2 + u ^ 2 / 24 + u ^ 3 / 720 + u ^ 4 / 40320)) =
        u * (c1 + c2 * u + c3 * u ^ 2 + c4 * u ^ 3) := by
      unfold c1 c2 c3 c4; ring
    suffices hcore : 0 ≤ c1 + c2 * u + c3 * u ^ 2 + c4 * u ^ 3 by
      have : 0 ≤ u * (c1 + c2 * u + c3 * u ^ 2 + c4 * u ^ 3) := mul_nonneg hu hcore
      linarith
    have hc1 : c1 = s / 18 := by unfold c1; rw [hp_s, ha_s]; ring
    have hc2 : c2 = -s * (3 - 4 * s) / 648 := by unfold c2; rw [hp_s, ha_s]; ring
    by_cases hs_half : s ≤ 1 / 4
    · have hc2_ge : -s / 216 ≤ c2 := by rw [hc2]; nlinarith [sq_nonneg s]
      have hc3_nn : 0 ≤ c3 := by
        have heq : c3 = (54 - 189 * s + 180 * s ^ 2 - 40 * s ^ 3) / 174960 := by
          unfold c3; rw [hp_s, ha_s]; ring
        rw [heq]
        have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
        nlinarith [sq_nonneg s]
      have hc4_ge : s * (9 / 250000 : ℝ) ≤ c4 := by
        set d : ℝ := 1 / 4 - s
        have hd0 : 0 ≤ d := by unfold d; linarith
        have hs_d : s = 1 / 4 - d := by unfold d; ring
        have hc4_d : c4 = (1000000 * c4) / 1000000 := by ring
        have hc4_lb : (9 : ℝ) / 1000000 ≤ c4 := by
          have hexp : c4 - 9 / 1000000 =
              (1340947 / 4408992000000 : ℝ) + (1823 / 44089920 : ℝ) * d +
                (25 / 419904 : ℝ) * d ^ 2 + (5 / 157464 : ℝ) * d ^ 3 +
                (1 / 157464 : ℝ) * d ^ 4 := by
            unfold c4; rw [hp_s, ha_s, hs_d]; ring
          have hpos : 0 ≤ (1340947 / 4408992000000 : ℝ) + (1823 / 44089920 : ℝ) * d +
              (25 / 419904 : ℝ) * d ^ 2 + (5 / 157464 : ℝ) * d ^ 3 +
              (1 / 157464 : ℝ) * d ^ 4 := by positivity
          linarith only [hexp, hpos]
        nlinarith only [hc4_lb, hs_half]
      have hcubic : 0 ≤ (1 / 18 : ℝ) - u / 216 + (9 / 250000) * u ^ 3 := by
        have hrew : (1 / 18 : ℝ) - u / 216 + (9 / 250000) * u ^ 3 =
            (9 / 250000 : ℝ) * (u - 7) ^ 2 * (u + 14) +
              (4471 / 6750000 : ℝ) * u + (34717 / 1125000 : ℝ) := by ring
        rw [hrew]; positivity
      have h1 : s * ((1 / 18 : ℝ) - u / 216 + (9 / 250000) * u ^ 3) ≤
          c1 + c2 * u + c4 * u ^ 3 := by
        have h2 : (-s / 216) * u ≤ c2 * u := mul_le_mul_of_nonneg_right hc2_ge hu
        have h3 : (s * (9 / 250000 : ℝ)) * u ^ 3 ≤ c4 * u ^ 3 :=
          mul_le_mul_of_nonneg_right hc4_ge (by positivity)
        rw [hc1]; linarith only [h2, h3]
      have h4 : 0 ≤ c3 * u ^ 2 := mul_nonneg hc3_nn (sq_nonneg u)
      have h5 : 0 ≤ s * ((1 / 18 : ℝ) - u / 216 + (9 / 250000) * u ^ 3) :=
        mul_nonneg hs0 hcubic
      linarith only [h1, h4, h5]
    · push Not at hs_half
      have hc2_ge : -s / 324 ≤ c2 := by rw [hc2]; nlinarith only [hs0, hs_half, sq_nonneg s]
      have hc3_ge : -s / 174960 ≤ c3 := by
        have heq : c3 + s / 174960 = (1 - 2 * s) * (54 - 80 * s + 20 * s ^ 2) / 174960 := by
          unfold c3; rw [hp_s, ha_s]; ring
        have h1 : 0 ≤ 1 - 2 * s := by linarith only [hs1]
        have h2 : 0 ≤ 54 - 80 * s + 20 * s ^ 2 := by nlinarith only [hs1, sq_nonneg s]
        have h3 : 0 ≤ (1 - 2 * s) * (54 - 80 * s + 20 * s ^ 2) / 174960 := by positivity
        linarith only [heq, h3]
      have hc4_ge : s * (391 / 88179840 : ℝ) ≤ c4 := by
        set d : ℝ := 1 / 2 - s
        have hd0 : 0 ≤ d := by unfold d; linarith only [hs1]
        have hs_d : s = 1 / 2 - d := by unfold d; ring
        have hc4_lb : (391 : ℝ) / 176359680 ≤ c4 := by
          have hexp : c4 - 391 / 176359680 =
              (1511 / 88179840 : ℝ) * d + (1 / 26244 : ℝ) * d ^ 2 +
                (1 / 39366 : ℝ) * d ^ 3 + (1 / 157464 : ℝ) * d ^ 4 := by
            unfold c4; rw [hp_s, ha_s, hs_d]; ring
          have hpos : 0 ≤ (1511 / 88179840 : ℝ) * d + (1 / 26244 : ℝ) * d ^ 2 +
              (1 / 39366 : ℝ) * d ^ 3 + (1 / 157464 : ℝ) * d ^ 4 := by positivity
          linarith only [hexp, hpos]
        nlinarith only [hc4_lb, hs1]
      have hcubic : 0 ≤ (1 / 18 : ℝ) - u / 324 - u ^ 2 / 174960 + (391 / 88179840) * u ^ 3 := by
        have hrew :
            88179840 * ((1 / 18 : ℝ) - u / 324 - u ^ 2 / 174960 + (391 / 88179840) * u ^ 3) =
            391 * u * (u - 16) ^ 2 +
              ((24016 * u - 372256) ^ 2 + 96728474624) / 48032 := by ring
        have hpos : 0 ≤ 391 * u * (u - 16) ^ 2 +
            ((24016 * u - 372256) ^ 2 + 96728474624) / 48032 := by positivity
        linarith only [hrew, hpos]
      have h1 : s * ((1 / 18 : ℝ) - u / 324 - u ^ 2 / 174960 + (391 / 88179840) * u ^ 3) ≤
          c1 + c2 * u + c3 * u ^ 2 + c4 * u ^ 3 := by
        have h2 : (-s / 324) * u ≤ c2 * u := mul_le_mul_of_nonneg_right hc2_ge hu
        have h3 : (-s / 174960) * u ^ 2 ≤ c3 * u ^ 2 := mul_le_mul_of_nonneg_right hc3_ge (sq_nonneg u)
        have h4 : (s * (391 / 88179840 : ℝ)) * u ^ 3 ≤ c4 * u ^ 3 :=
          mul_le_mul_of_nonneg_right hc4_ge (by positivity)
        rw [hc1]; linarith only [h2, h3, h4]
      have h5 : 0 ≤ s * ((1 / 18 : ℝ) - u / 324 - u ^ 2 / 174960 + (391 / 88179840) * u ^ 3) :=
        mul_nonneg hs0 hcubic
      linarith only [h1, h5]
  linarith

private lemma g_lower_case1 {p : ℝ} (hp1 : 1 / 6 ≤ p) (hp2 : p ≤ 1 / 3) :
    ((4 / 3) * p + 2 / 9) * Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  set r : ℝ := Real.sqrt (1 - 2 * p)
  have hr_sq : r ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
  have hp_eq : p = (1 - r ^ 2) / 2 := by linarith
  set r0 : ℝ := 1 / Real.sqrt 3
  set r1 : ℝ := Real.sqrt (2 / 3)
  have hr0_pos : 0 < r0 := by unfold r0; positivity
  have hr0_sq : r0 ^ 2 = 1 / 3 := by
    unfold r0; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hr1_nn : 0 ≤ r1 := Real.sqrt_nonneg _
  have hr1_sq : r1 ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hr_ge : r0 ≤ r := by
    have h1 : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith only [hr_sq, hr0_sq, hp2, h1, hr0_pos]
  have hr_le : r ≤ r1 := by
    have h1 : 0 ≤ r := Real.sqrt_nonneg _
    nlinarith only [hr_sq, hr1_sq, hp1, h1, hr1_nn]
  have hr1_lt : r1 < 1 := by nlinarith only [hr1_sq, hr1_nn]
  let h : ℝ → ℝ := fun x =>
    9 * x * (1 + c * (1 - x ^ 2) / 2) / (8 - 6 * x ^ 2) - Real.log ((1 + x) / (1 - x))
  have hh_deriv : ∀ x ∈ Set.Icc r0 r1,
      HasDerivAt h
        ((9 * (1 + c / 2 - 3 * c / 2 * x ^ 2) * (8 - 6 * x ^ 2) +
            108 * x ^ 2 * (1 + c / 2 - c / 2 * x ^ 2)) / (8 - 6 * x ^ 2) ^ 2 -
          2 / (1 - x ^ 2)) x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hr0_pos hx.1
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx.2 hr1_lt
    have hden_pos : 0 < 8 - 6 * x ^ 2 := by nlinarith only [hx.2, hx_pos, hr1_sq, hr1_nn]
    have hlog := hasDerivAt_log_one_add_div_one_sub (by linarith) hx_lt1
    have hnum_d : HasDerivAt (fun s : ℝ => 9 * s * (1 + c * (1 - s ^ 2) / 2))
        (9 * (1 + c / 2 - 3 * c / 2 * x ^ 2)) x := by
      have ha : HasDerivAt (fun s : ℝ => 9 * s) (9 * 1) x := by
        simpa using (hasDerivAt_id x).const_mul (9 : ℝ)
      have hb : HasDerivAt (fun s : ℝ => 1 + c * (1 - s ^ 2) / 2)
          (0 + c * (0 - 2 * x) / 2) x := by
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact (hasDerivAt_const x (1 : ℝ)).add
          ((((hasDerivAt_const x (1 : ℝ)).sub hsq).const_mul c).div_const (2 : ℝ))
      exact (ha.mul hb).congr_deriv (by ring)
    have hden_d : HasDerivAt (fun s : ℝ => 8 - 6 * s ^ 2) (-12 * x) x := by
      have hsq : HasDerivAt (fun s : ℝ => 6 * s ^ 2) (6 * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (6 : ℝ)
      exact ((hasDerivAt_const x (8 : ℝ)).sub hsq).congr_deriv (by ring)
    exact ((hnum_d.div hden_d (ne_of_gt hden_pos)).sub hlog).congr_deriv (by ring)
  have hh_mono : MonotoneOn h (Set.Icc r0 r1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc r0 r1)
    · exact fun x hx => (hh_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hh_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ∈ Set.Icc r0 r1 := interior_subset hx
      rw [(hh_deriv x hxm).deriv]
      set u : ℝ := x ^ 2
      have hx_pos : 0 < x := lt_of_lt_of_le hr0_pos hxm.1
      have hu1 : 1 / 3 ≤ u := by nlinarith only [hxm.1, hr0_sq, hr0_pos, hx_pos]
      have hu2 : u ≤ 2 / 3 := by nlinarith only [hxm.2, hr1_sq, hr1_nn, hx_pos]
      have hden1 : 0 < (8 - 6 * u) ^ 2 := by nlinarith only [hu2]
      have hden2 : 0 < 1 - u := by linarith only [hu2]
      rw [sub_nonneg, div_le_div_iff₀ hden2 hden1]
      set d : ℝ := u - 1 / 3
      have hd0 : 0 ≤ d := by unfold d; linarith only [hu1]
      have hd1 : d ≤ 1 / 3 := by unfold d; linarith only [hu2]
      have hd3 : d ^ 3 ≤ d / 9 := by nlinarith only [hd0, hd1, sq_nonneg d]
      have ⟨hc_lo, hc_hi⟩ := c_bounds
      have hP_eq :
          (9 * (1 + c / 2 - 3 * c / 2 * u) * (8 - 6 * u) +
              108 * u * (1 + c / 2 - c / 2 * u)) * (1 - u) -
            2 * (8 - 6 * u) ^ 2 =
          (-56 + 36 * c) + (174 - 117 * c) * u + (-126 + 108 * c) * u ^ 2 - 27 * c * u ^ 3 := by
        ring
      have hP_lo : 0 ≤ (-56 + 36 * (156 / 100 : ℝ)) + (174 - 117 * (156 / 100)) * u +
          (-126 + 108 * (156 / 100)) * u ^ 2 - 27 * (156 / 100) * u ^ 3 := by
        have hrew : (-56 + 36 * (156 / 100 : ℝ)) + (174 - 117 * (156 / 100)) * u +
            (-126 + 108 * (156 / 100)) * u ^ 2 - 27 * (156 / 100) * u ^ 3 =
            (48 / 100 : ℝ) + (576 / 100) * d + (36 / 100) * d ^ 2 - (4212 / 100) * d ^ 3 := by
          unfold d; ring
        rw [hrew]
        nlinarith only [hd0, hd3, sq_nonneg d]
      have hP_hi : 0 ≤ (-56 + 36 * (157 / 100 : ℝ)) + (174 - 117 * (157 / 100)) * u +
          (-126 + 108 * (157 / 100)) * u ^ 2 - 27 * (157 / 100) * u ^ 3 := by
        have hrew : (-56 + 36 * (157 / 100 : ℝ)) + (174 - 117 * (157 / 100)) * u +
            (-126 + 108 * (157 / 100)) * u ^ 2 - 27 * (157 / 100) * u ^ 3 =
            (56 / 100 : ℝ) + (522 / 100) * d + (117 / 100) * d ^ 2 - (4239 / 100) * d ^ 3 := by
          unfold d; ring
        rw [hrew]
        nlinarith only [hd0, hd3, sq_nonneg d]
      have hlin :
          (-56 + 36 * c) + (174 - 117 * c) * u + (-126 + 108 * c) * u ^ 2 - 27 * c * u ^ 3 =
          100 * (157 / 100 - c) *
            ((-56 + 36 * (156 / 100 : ℝ)) + (174 - 117 * (156 / 100)) * u +
              (-126 + 108 * (156 / 100)) * u ^ 2 - 27 * (156 / 100) * u ^ 3) +
          100 * (c - 156 / 100) *
            ((-56 + 36 * (157 / 100 : ℝ)) + (174 - 117 * (157 / 100)) * u +
              (-126 + 108 * (157 / 100)) * u ^ 2 - 27 * (157 / 100) * u ^ 3) := by
        ring
      have hpos : 0 ≤ (-56 + 36 * c) + (174 - 117 * c) * u +
          (-126 + 108 * c) * u ^ 2 - 27 * c * u ^ 3 := by
        rw [hlin]
        nlinarith only [hc_lo, hc_hi, hP_lo, hP_hi]
      linarith only [hP_eq, hpos]
  have hh0 : h r0 = 0 := by
    unfold h
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hs3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hratio : (1 + r0) / (1 - r0) = 2 + Real.sqrt 3 := by
      unfold r0
      have hne : 1 - 1 / Real.sqrt 3 ≠ 0 := by
        have : (1 : ℝ) < Real.sqrt 3 := by nlinarith only [hs3_sq, hs3]
        intro h0; field_simp at h0; linarith
      have hsne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
      rw [div_eq_iff hne]
      have h1 : (2 + Real.sqrt 3) * (1 - 1 / Real.sqrt 3) =
          1 + 1 / Real.sqrt 3 + (Real.sqrt 3 ^ 2 - 3) / Real.sqrt 3 := by
        field_simp; ring
      rw [h1, hs3_sq]; ring
    rw [hratio, hr0_sq]
    unfold r0 c
    have hsne : Real.sqrt 3 ≠ 0 := ne_of_gt hs3
    field_simp
    ring_nf
  have hhr : 0 ≤ h r := by
    rw [← hh0]
    exact hh_mono ⟨le_rfl, le_trans hr_ge hr_le⟩ ⟨hr_ge, hr_le⟩ hr_ge
  have hden_pos : 0 < 8 - 6 * r ^ 2 := by linarith only [hr_sq, hp1]
  have hmul : Real.log ((1 + r) / (1 - r)) * (8 - 6 * r ^ 2) ≤
      9 * r * (1 + c * (1 - r ^ 2) / 2) := by
    dsimp only [h] at hhr
    have h1 : Real.log ((1 + r) / (1 - r)) ≤ 9 * r * (1 + c * (1 - r ^ 2) / 2) / (8 - 6 * r ^ 2) :=
      by linarith only [hhr]
    exact (le_div_iff₀ hden_pos).mp h1
  have h43 : (4 / 3) * p + 2 / 9 = (8 - 6 * r ^ 2) / 9 := by rw [hp_eq]; ring
  rw [h43, hp_eq]
  linarith only [hmul]

private lemma main_case1 {p : ℝ} (hp1 : 1 / 6 ≤ p) (hp2 : p ≤ 1 / 3) {t : ℝ} :
    4 * Real.log (1 - p + p * Real.cosh t) *
      Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  have hA_pos : 0 < 1 - p + p * Real.cosh t := by
    have hc1 : 1 ≤ Real.cosh t := Real.one_le_cosh t
    nlinarith only [hp1, hp2, hc1]
  have hlogA : Real.log (1 - p + p * Real.cosh t) ≤ ((4 / 3) * p + 2 / 9) * t ^ 2 / 4 := by
    calc Real.log (1 - p + p * Real.cosh t)
        ≤ Real.log (Real.exp (((4 / 3) * p + 2 / 9) * t ^ 2 / 4)) :=
          Real.log_le_log hA_pos (exp_case1_bound hp1 hp2 t)
      _ = ((4 / 3) * p + 2 / 9) * t ^ 2 / 4 := Real.log_exp _
  have hr_pos : 0 < Real.sqrt (1 - 2 * p) := Real.sqrt_pos.mpr (by linarith)
  have hr_lt1 : Real.sqrt (1 - 2 * p) < 1 := by
    have hsq : Real.sqrt (1 - 2 * p) ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
    nlinarith only [hsq, hr_pos, hp1]
  have hlogr_nonneg : 0 ≤ Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) := by
    apply Real.log_nonneg
    rw [one_le_div (by linarith)]
    linarith
  have hg := g_lower_case1 hp1 hp2
  calc 4 * Real.log (1 - p + p * Real.cosh t) *
        Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p)))
      ≤ 4 * (((4 / 3) * p + 2 / 9) * t ^ 2 / 4) *
          Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) := by
        nlinarith only [hlogA, hlogr_nonneg]
    _ = t ^ 2 * (((4 / 3) * p + 2 / 9) *
          Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p)))) := by ring
    _ ≤ t ^ 2 * ((1 + c * p) * Real.sqrt (1 - 2 * p)) :=
        mul_le_mul_of_nonneg_left hg (sq_nonneg t)
    _ = t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by ring

/-! ## Section 3: Case 2 (`0 < p ≤ 1/6` and `s = p^2 * exp t ≥ 1`) -/

private lemma A_eq_s {p t : ℝ} (hp : 0 < p) :
    1 - p + p * Real.cosh t =
      (p ^ 2 * Real.exp t) / (2 * p) *
        (1 + 2 * p * (1 - p) / (p ^ 2 * Real.exp t) +
          p ^ 4 / (p ^ 2 * Real.exp t) ^ 2) := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpne : p ≠ 0 := ne_of_gt hp
  have hene : Real.exp t ≠ 0 := ne_of_gt (Real.exp_pos t)
  field_simp
  ring

private lemma ratio_r_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    (1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p)) =
      (1 + Real.sqrt (1 - 2 * p)) ^ 2 / (2 * p) := by
  have hsq : Real.sqrt (1 - 2 * p) ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
  have hr_lt1 : Real.sqrt (1 - 2 * p) < 1 := by
    have : 0 ≤ Real.sqrt (1 - 2 * p) := Real.sqrt_nonneg _
    nlinarith only [hsq, this, hp0]
  have h1 : 1 - Real.sqrt (1 - 2 * p) ≠ 0 := by linarith
  have h2 : 2 * p ≠ 0 := by linarith
  rw [div_eq_div_iff h1 h2]
  nlinarith only [hsq]

private lemma subcase_2a {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 6) (ht : 0 < t)
    (hs : 2 ≤ p ^ 2 * Real.exp t) :
    4 * Real.log (1 - p + p * Real.cosh t) *
      Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  set s : ℝ := p ^ 2 * Real.exp t
  set r : ℝ := Real.sqrt (1 - 2 * p)
  set q : ℝ := 1 - r
  have hr_sq : r ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_ge : (816 : ℝ) / 1000 ≤ r := by nlinarith only [hr_sq, hr_pos, hp1]
  have hr_lt1 : r < 1 := by nlinarith only [hr_sq, hr_pos, hp0]
  have hq0 : 0 < q := by unfold q; linarith
  have hq1 : q ≤ 184 / 1000 := by unfold q; linarith
  have hp_q : p = q - q ^ 2 / 2 := by unfold q at *; nlinarith only [hr_sq]
  set u : ℝ := 2 * p * (1 - p) / s + p ^ 4 / s ^ 2
  have hs_pos : 0 < s := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hu_nn : 0 ≤ u := by unfold u; positivity
  have hu_pos : 0 < 1 + u := by linarith
  have hA_eq : 1 - p + p * Real.cosh t = s / (2 * p) * (1 + u) := by
    simpa [s, u, add_assoc] using A_eq_s (t := t) hp0
  have hrat_eq : (1 + r) / (1 - r) = (1 + r) ^ 2 / (2 * p) := ratio_r_eq hp0 (by linarith)
  have hprod : (1 - p + p * Real.cosh t) * ((1 + r) / (1 - r)) =
      Real.exp t * ((1 + r) ^ 2 / 4 * (1 + u)) := by
    rw [hA_eq, hrat_eq]
    unfold s
    have hpne : p ≠ 0 := ne_of_gt hp0
    field_simp
    ring
  have hA_pos : 0 < 1 - p + p * Real.cosh t := by rw [hA_eq]; positivity
  have hrat_pos : 0 < (1 + r) / (1 - r) := by rw [hrat_eq]; positivity
  have hsum_log : Real.log (1 - p + p * Real.cosh t) + Real.log ((1 + r) / (1 - r)) =
      t + Real.log ((1 + r) ^ 2 / 4 * (1 + u)) := by
    rw [← Real.log_mul (ne_of_gt hA_pos) (ne_of_gt hrat_pos), hprod,
      Real.log_mul (ne_of_gt (Real.exp_pos t)) (by positivity), Real.log_exp]
  have hu_le : u ≤ p * (1 - p) + p ^ 4 / 4 := by
    unfold u
    have h1 : 2 * p * (1 - p) / s ≤ 2 * p * (1 - p) / 2 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hs
    have h2 : p ^ 4 / s ^ 2 ≤ p ^ 4 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith only [hs])
    linarith only [h1, h2]
  have hval_le : (1 + r) ^ 2 / 4 * (1 + u) ≤ 1 := by
    have h1r : 1 + r = 2 - q := by unfold q; ring
    have hp_le_q : p ≤ q := by nlinarith only [hp_q, sq_nonneg q]
    have hp4_le : p ^ 4 ≤ q ^ 4 := by
      have hp2 : p ^ 2 ≤ q ^ 2 := by nlinarith only [hp0, hp_le_q]
      nlinarith only [hp2, sq_nonneg p, sq_nonneg q]
    have hu_q : 1 + u ≤ 1 + q - (3 / 2) * q ^ 2 + q ^ 3 := by
      have : p * (1 - p) + p ^ 4 / 4 = q - (3 / 2) * q ^ 2 + q ^ 3 - q ^ 4 / 4 + p ^ 4 / 4 := by
        rw [hp_q]; ring
      linarith only [hu_le, hp4_le, this]
    have hpoly : 4 - (2 - q) ^ 2 * (1 + q - (3 / 2) * q ^ 2 + q ^ 3) =
        q ^ 2 * (9 - 11 * q + (11 / 2) * q ^ 2 - q ^ 3) := by ring
    have hpoly_nn : 0 ≤ q ^ 2 * (9 - 11 * q + (11 / 2) * q ^ 2 - q ^ 3) := by
      have h1 : 0 ≤ 9 - 11 * q := by linarith only [hq1]
      have h2 : 0 ≤ q ^ 2 * (11 / 2 - q) := by nlinarith only [hq1, sq_nonneg q]
      have h3 : 9 - 11 * q + (11 / 2) * q ^ 2 - q ^ 3 = (9 - 11 * q) + q ^ 2 * (11 / 2 - q) := by ring
      nlinarith only [h1, h2, h3, sq_nonneg q]
    rw [h1r]
    nlinarith only [hu_q, hpoly, hpoly_nn, sq_nonneg (2 - q)]
  have hlog_val_le : Real.log ((1 + r) ^ 2 / 4 * (1 + u)) ≤ 0 :=
    Real.log_nonpos (by positivity) hval_le
  have hsum_le : Real.log (1 - p + p * Real.cosh t) + Real.log ((1 + r) / (1 - r)) ≤ t := by
    linarith only [hsum_log, hlog_val_le]
  have hsum_nn : 0 ≤ Real.log (1 - p + p * Real.cosh t) + Real.log ((1 + r) / (1 - r)) := by
    have h1 : 0 ≤ Real.log (1 - p + p * Real.cosh t) :=
      Real.log_nonneg (by nlinarith only [hp0, Real.one_le_cosh t])
    have h2 : 0 ≤ Real.log ((1 + r) / (1 - r)) := by
      apply Real.log_nonneg; rw [one_le_div (by linarith only [hr_lt1])]; linarith only [hr_pos]
    linarith only [h1, h2]
  have hcpr_ge : 1 ≤ (1 + c * p) * r := by
    have hc_lo := c_bounds.1
    have h1 : (1 + (156 / 100 : ℝ) * p) * r ≤ (1 + c * p) * r :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hc_lo, hp0]) (le_of_lt hr_pos)
    have h2 : (1 + (156 / 100 : ℝ) * p) * r - 1 =
        q * ((56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2) := by
      rw [hp_q, show r = 1 - q by unfold q; ring]; ring
    have h3 : 0 ≤ (56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2 := by
      nlinarith only [hq1, sq_nonneg q]
    nlinarith only [h1, h2, h3, hq0]
  have hamgm : 4 * Real.log (1 - p + p * Real.cosh t) * Real.log ((1 + r) / (1 - r)) ≤
      (Real.log (1 - p + p * Real.cosh t) + Real.log ((1 + r) / (1 - r))) ^ 2 := by
    nlinarith only [sq_nonneg (Real.log (1 - p + p * Real.cosh t) - Real.log ((1 + r) / (1 - r)))]
  have hsq_le : (Real.log (1 - p + p * Real.cosh t) + Real.log ((1 + r) / (1 - r))) ^ 2 ≤ t ^ 2 := by
    nlinarith only [hsum_nn, hsum_le, ht]
  nlinarith only [hamgm, hsq_le, hcpr_ge, sq_nonneg t]

private lemma subcase_2b {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 6)
    (hs1 : 1 ≤ p ^ 2 * Real.exp t) (hs2 : p ^ 2 * Real.exp t ≤ 2) :
    4 * Real.log (1 - p + p * Real.cosh t) *
      Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  set s : ℝ := p ^ 2 * Real.exp t
  set r : ℝ := Real.sqrt (1 - 2 * p)
  set q : ℝ := 1 - r
  set L : ℝ := -Real.log p
  set y : ℝ := Real.log s
  set b : ℝ := Real.log 2
  have hr_sq : r ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr_ge : (816 : ℝ) / 1000 ≤ r := by nlinarith only [hr_sq, hr_pos, hp1]
  have hr_lt1 : r < 1 := by nlinarith only [hr_sq, hr_pos, hp0]
  have hq0 : 0 < q := by unfold q; linarith
  have hq1 : q ≤ 184 / 1000 := by unfold q; linarith
  have hp_q : p = q - q ^ 2 / 2 := by unfold q at *; nlinarith only [hr_sq]
  have ⟨hb_lo, hb_hi⟩ := log_two_bounds
  have hL_ge : (179 : ℝ) / 100 ≤ L := by
    have h6 : Real.log 6 ≤ L := by
      unfold L
      rw [← Real.log_inv]
      apply Real.log_le_log (by norm_num)
      rw [le_inv_comm₀ (by norm_num) hp0]
      linarith
    linarith only [h6, log_six_bounds.1]
  have hy0 : 0 ≤ y := Real.log_nonneg hs1
  have hy_le_b : y ≤ b := Real.log_le_log (by linarith) hs2
  have ht_eq : t = 2 * L + y := by
    unfold y s L
    rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hp0)) (ne_of_gt (Real.exp_pos t)),
      Real.log_pow, Real.log_exp]
    push_cast; ring
  -- Bound u = 2p(1-p)/s + p^4/s^2 by U = 2*(q - 3/2*q^2 + q^3)/(1+y) + q^4
  set u : ℝ := 2 * p * (1 - p) / s + p ^ 4 / s ^ 2
  set U : ℝ := 2 * (q - (3 / 2) * q ^ 2 + q ^ 3) / (1 + y) + q ^ 4
  have h1p_pos : 0 < 1 - p := by linarith
  have hs_pos : 0 < s := by linarith
  have hu_nn : 0 ≤ u := by unfold u; positivity
  have hu1_pos : 0 < 1 + u := by linarith
  have hs_ge_y : 1 + y ≤ s := by
    have h1 := Real.add_one_le_exp y
    rw [show Real.exp y = s from Real.exp_log hs_pos] at h1
    linarith
  have hu_le_U : u ≤ U := by
    unfold u U
    have hp_le_q : p ≤ q := by nlinarith only [hp_q, sq_nonneg q]
    have hp1p : p * (1 - p) ≤ q - (3 / 2) * q ^ 2 + q ^ 3 := by
      rw [hp_q]; nlinarith only [sq_nonneg (q ^ 2)]
    have hq_nn : 0 ≤ 2 * (q - (3 / 2) * q ^ 2 + q ^ 3) := by nlinarith only [hq0, hq1, sq_nonneg q]
    have h1 : 2 * p * (1 - p) / s ≤ 2 * (q - (3 / 2) * q ^ 2 + q ^ 3) / (1 + y) := by
      calc 2 * p * (1 - p) / s
          ≤ 2 * (q - (3 / 2) * q ^ 2 + q ^ 3) / s :=
            div_le_div_of_nonneg_right (by linarith only [hp1p]) (le_of_lt hs_pos)
        _ ≤ 2 * (q - (3 / 2) * q ^ 2 + q ^ 3) / (1 + y) :=
            div_le_div_of_nonneg_left hq_nn (by linarith only [hy0]) hs_ge_y
    have h2 : p ^ 4 / s ^ 2 ≤ q ^ 4 := by
      have hp4 : p ^ 4 ≤ q ^ 4 := by
        have hp2 : p ^ 2 ≤ q ^ 2 := by nlinarith only [hp0, hp_le_q]
        nlinarith only [hp2, sq_nonneg p, sq_nonneg q]
      have hs2_ge1 : 1 ≤ s ^ 2 := by nlinarith only [hs1]
      calc p ^ 4 / s ^ 2 ≤ p ^ 4 / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hs2_ge1
        _ = p ^ 4 := div_one _
        _ ≤ q ^ 4 := hp4
    linarith only [h1, h2]
  -- Upper bounds on the two positive log factors
  have hlogA_eq : Real.log (1 - p + p * Real.cosh t) = L + y - b + Real.log (1 + u) := by
    have hA_s : 1 - p + p * Real.cosh t = s / (2 * p) * (1 + u) := by
      simpa [s, u, add_assoc] using A_eq_s (t := t) hp0
    rw [hA_s]
    have hsp : 0 < s / (2 * p) := by positivity
    rw [Real.log_mul (ne_of_gt hsp) (ne_of_gt hu1_pos),
      Real.log_div (ne_of_gt hs_pos) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hp0)]
    unfold L y b; ring
  have hlogr_eq : Real.log ((1 + r) / (1 - r)) = L + b + 2 * Real.log ((1 + r) / 2) := by
    rw [ratio_r_eq hp0 (by linarith)]
    have hrew : (1 + r) ^ 2 / (2 * p) = (2 / p) * ((1 + r) / 2) ^ 2 := by
      have hpne : p ≠ 0 := ne_of_gt hp0
      field_simp
    rw [hrew, Real.log_mul (by positivity) (by positivity),
      Real.log_div (by norm_num) (ne_of_gt hp0), Real.log_pow]
    unfold L b; push_cast; ring
  have hF1 : Real.log (1 - p + p * Real.cosh t) ≤ L + y - b + U := by
    rw [hlogA_eq]
    have h1 : Real.log (1 + u) ≤ u := by
      have := Real.log_le_sub_one_of_pos hu1_pos
      linarith only [this]
    linarith only [h1, hu_le_U]
  have hF2 : Real.log ((1 + r) / (1 - r)) ≤ L + b - q := by
    rw [hlogr_eq]
    have h1 : Real.log ((1 + r) / 2) ≤ (1 + r) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by linarith only [hr_pos])
    have hq_def : q = 1 - r := rfl
    linarith only [h1, hq_def]
  have hlogA_nn : 0 ≤ Real.log (1 - p + p * Real.cosh t) :=
    Real.log_nonneg (by nlinarith only [hp0, Real.one_le_cosh t])
  have hlogr_nn : 0 ≤ Real.log ((1 + r) / (1 - r)) := by
    apply Real.log_nonneg; rw [one_le_div (by linarith only [hr_lt1])]; linarith only [hr_pos]
  -- Quadratic expansion in d = L - 179/100 >= 0
  set L0 : ℝ := 179 / 100
  set d : ℝ := L - L0
  have hd0 : 0 ≤ d := sub_nonneg.mpr hL_ge
  set delta : ℝ := (1 + (156 / 100) * p) * r - 1
  have hdelta_eq : delta = q * ((56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2) := by
    unfold delta
    rw [hp_q, show r = 1 - q by unfold q; ring]; ring
  have hdelta_nn : 0 ≤ delta := by
    rw [hdelta_eq]
    have h1 : 0 ≤ (56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2 := by
      nlinarith only [hq1, sq_nonneg q]
    nlinarith only [hq0, h1]
  have hcpr_ge : 1 + delta ≤ (1 + c * p) * r := by
    dsimp only [delta]
    have hc_lo := c_bounds.1
    have h1 : (1 + (156 / 100 : ℝ) * p) * r ≤ (1 + c * p) * r :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hc_lo, hp0]) (le_of_lt hr_pos)
    linarith only [h1]
  -- Step (i): (2*L0 + y) * delta >= U - q
  have hB1 : U - q ≤ (2 * L0 + y) * delta := by
    have h1y : 0 < 1 + y := by linarith only [hy0]
    suffices hmul : (U - q) * (1 + y) ≤ (2 * L0 + y) * (1 + y) * delta by nlinarith only [hmul, h1y]
    have hLHS : (U - q) * (1 + y) = q * (1 - y - 3 * q + 2 * q ^ 2 + (1 + y) * q ^ 3) := by
      unfold U
      have hne : 1 + y ≠ 0 := ne_of_gt h1y
      field_simp; ring
    have hRHS : (2 * L0 + y) * (1 + y) * delta =
        q * ((2 * L0 + y) * (1 + y) * ((56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2)) := by
      rw [hdelta_eq]; ring
    rw [hLHS, hRHS]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hq0)
    have hpos_coef : 0 ≤ (56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2 := by
      nlinarith only [hq1, sq_nonneg q]
    have hy_step : (2 * L0) * ((56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2) ≤
        (2 * L0 + y) * (1 + y) * ((56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2) := by
      have h1 : 2 * L0 ≤ (2 * L0 + y) * (1 + y) := by
        dsimp only [L0]; nlinarith only [hy0]
      exact mul_le_mul_of_nonneg_right h1 hpos_coef
    have hy_rhs : 1 - y - 3 * q + 2 * q ^ 2 + (1 + y) * q ^ 3 ≤
        1 - 3 * q + 2 * q ^ 2 + q ^ 3 := by
      have hq3 : q ^ 3 ≤ 1 := by nlinarith only [hq0, hq1, sq_nonneg q]
      nlinarith only [hy0, hq3]
    have h0 : 1 - 3 * q + 2 * q ^ 2 + q ^ 3 ≤
        (2 * L0) * ((56 / 100 : ℝ) - (234 / 100) * q + (78 / 100) * q ^ 2) := by
      have hL0_val : L0 = 179 / 100 := rfl
      have hq3 : q ^ 3 ≤ (184 / 1000 : ℝ) * q ^ 2 := by nlinarith only [hq0, hq1, sq_nonneg q]
      nlinarith only [hL0_val, hq0, hq1, hq3, sq_nonneg q]
    linarith only [hy_step, hy_rhs, h0]
  -- Step (ii): B0 >= 0
  have hB0 : 0 ≤ (2 * L0 + y) ^ 2 * (1 + delta) - 4 * (L0 + y - b + U) * (L0 + b - q) := by
    have hident :
        (2 * L0 + y) ^ 2 * (1 + delta) - 4 * (L0 + y - b + U) * (L0 + b - q) =
        (2 * L0 + y) ^ 2 * delta - 2 * (2 * L0 + y) * (U - q) +
          (2 * b - y - 2 * U) * (2 * b - y - 2 * q) := by ring
    rw [hident]
    set z : ℝ := 2 * q * (1 - (5 / 4) * q)
    set Us : ℝ := z / (1 + y)
    have h1y : 0 < 1 + y := by linarith only [hy0]
    have hy7 : y ≤ 7 / 10 := by linarith only [hy_le_b, hb_hi]
    have hU_le_Us : U ≤ Us := by
      unfold U Us z
      have hne : 1 + y ≠ 0 := ne_of_gt h1y
      rw [← sub_nonneg]
      have hsub : 2 * q * (1 - 5 / 4 * q) / (1 + y) -
          (2 * (q - 3 / 2 * q ^ 2 + q ^ 3) / (1 + y) + q ^ 4) =
          q ^ 2 * (1 / 2 - 2 * q - (1 + y) * q ^ 2) / (1 + y) := by
        field_simp; ring
      rw [hsub]
      have hq2_le : q ^ 2 ≤ (184 / 1000 : ℝ) ^ 2 := by nlinarith only [hq0, hq1]
      have hnum : 0 ≤ 1 / 2 - 2 * q - (1 + y) * q ^ 2 := by
        nlinarith only [hq1, hy7, hq2_le, sq_nonneg q]
      positivity
    have hz_nn : 0 ≤ z := by unfold z; nlinarith only [hq0, hq1]
    have hz_le : z ≤ 284 / 1000 := by
      unfold z
      nlinarith only [hq1, sq_nonneg (q - 184 / 1000)]
    have hUs_le : Us ≤ 284 / 1000 := by
      unfold Us
      calc z / (1 + y) ≤ z / 1 := div_le_div_of_nonneg_left hz_nn (by norm_num) (by linarith only [hy0])
        _ = z := div_one _
        _ ≤ 284 / 1000 := hz_le
    have hf1_pos : 0 ≤ 1386 / 1000 - y - 2 * Us := by linarith only [hy7, hUs_le]
    have hf2_pos : 0 ≤ 1386 / 1000 - y - 2 * q := by linarith only [hy7, hq1]
    have hprod_ge : (1386 / 1000 - y - 2 * Us) * (1386 / 1000 - y - 2 * q) ≤
        (2 * b - y - 2 * U) * (2 * b - y - 2 * q) := by
      have ha : 1386 / 1000 - y - 2 * Us ≤ 2 * b - y - 2 * U := by linarith only [hb_lo, hU_le_Us]
      have hb' : 1386 / 1000 - y - 2 * q ≤ 2 * b - y - 2 * q := by linarith only [hb_lo]
      nlinarith only [hf1_pos, hf2_pos, ha, hb']
    have h2L0y_nn : 0 ≤ 2 * L0 + y := by dsimp only [L0]; linarith only [hy0]
    by_cases hUq : U ≤ q
    · have hterm1 : 0 ≤ (2 * L0 + y) ^ 2 * delta := by positivity
      have hterm2 : 0 ≤ -2 * (2 * L0 + y) * (U - q) := by nlinarith only [h2L0y_nn, hUq]
      nlinarith only [hterm1, hterm2, hf1_pos, hf2_pos, hprod_ge]
    · push Not at hUq
      have hcore : -(2 * L0 + y) * (Us - q) ≤
          (2 * L0 + y) ^ 2 * delta - 2 * (2 * L0 + y) * (U - q) := by
        nlinarith only [hB1, h2L0y_nn, hU_le_Us]
      suffices hmain_y : (2 * L0 + y) * (Us - q) ≤
          (1386 / 1000 - y - 2 * Us) * (1386 / 1000 - y - 2 * q) by
        have hsum := add_le_add hcore (le_trans hmain_y hprod_ge)
        rw [show -(2 * L0 + y) * (Us - q) + (2 * L0 + y) * (Us - q) = 0 by ring] at hsum
        exact hsum
      suffices hmul_y : (2 * L0 + y) * ((Us - q) * (1 + y)) ≤
          ((1386 / 1000 - y - 2 * Us) * (1 + y)) * (1386 / 1000 - y - 2 * q) by
        nlinarith only [hmul_y, h1y]
      have hUs_sub : (Us - q) * (1 + y) = q * (1 - (5 / 2) * q - y) := by
        unfold Us z
        have hne : 1 + y ≠ 0 := ne_of_gt h1y
        field_simp; ring
      have hUs_1y : (1386 / 1000 - y - 2 * Us) * (1 + y) = (1386 / 1000 - y) * (1 + y) - 2 * z := by
        unfold Us
        have hne : 1 + y ≠ 0 := ne_of_gt h1y
        field_simp
      rw [hUs_sub, hUs_1y]
      have hq_quad : q * (1 - (5 / 2) * q - y) ≤ (1 - y) ^ 2 / 10 := by
        nlinarith only [sq_nonneg (q - (1 - y) / 5)]
      have hfac1 : (1386 / 1000 - y) * (1 + y) - 568 / 1000 ≤ (1386 / 1000 - y) * (1 + y) - 2 * z := by
        linarith only [hz_le]
      have hfac1_nn : 0 ≤ (1386 / 1000 - y) * (1 + y) - 568 / 1000 := by
        nlinarith only [hy0, hy7]
      have hfac2 : 1018 / 1000 - y ≤ 1386 / 1000 - y - 2 * q := by linarith only [hq1]
      have hfac2_nn : 0 ≤ 1018 / 1000 - y := by linarith only [hy7]
      have hP5 : (2 * L0 + y) * ((1 - y) ^ 2 / 10) ≤
          ((1386 / 1000 - y) * (1 + y) - 568 / 1000) * (1018 / 1000 - y) := by
        have hL0_val : L0 = 179 / 100 := rfl
        rw [hL0_val]
        have hdiff :
            ((1386 / 1000 - y) * (1 + y) - 568 / 1000) * (1018 / 1000 - y) -
              (2 * (179 / 100) + y) * ((1 - y) ^ 2 / 10) =
            (9 / 10 : ℝ) * y * (y - 3 / 4) ^ 2 +
              ((474724 / 1000000 : ℝ) - (315302 / 1000000) * y - (212 / 1000) * y ^ 2) := by
          ring
        have hrem : 0 ≤ (474724 / 1000000 : ℝ) - (315302 / 1000000) * y - (212 / 1000) * y ^ 2 := by
          nlinarith only [hy0, hy7]
        have hsq_t : 0 ≤ (9 / 10 : ℝ) * y * (y - 3 / 4) ^ 2 := by positivity
        linarith only [hdiff, hrem, hsq_t]
      have hstep1 : (2 * L0 + y) * (q * (1 - 5 / 2 * q - y)) ≤ (2 * L0 + y) * ((1 - y) ^ 2 / 10) :=
        mul_le_mul_of_nonneg_left hq_quad h2L0y_nn
      nlinarith only [hstep1, hP5, hfac1, hfac1_nn, hfac2, hfac2_nn]
  -- Assemble Q(L) >= 0
  have hQ_ident :
      (2 * L + y) ^ 2 * (1 + delta) - 4 * (L + y - b + U) * (L + b - q) =
      4 * delta * d ^ 2 + 4 * ((2 * L0 + y) * delta - (U - q)) * d +
        ((2 * L0 + y) ^ 2 * (1 + delta) - 4 * (L0 + y - b + U) * (L0 + b - q)) := by
    unfold d; ring
  have hQ_nn : 0 ≤ (2 * L + y) ^ 2 * (1 + delta) - 4 * (L + y - b + U) * (L + b - q) := by
    rw [hQ_ident]
    have h1 : 0 ≤ 4 * delta * d ^ 2 := by positivity
    have h2 : 0 ≤ 4 * ((2 * L0 + y) * delta - (U - q)) * d := by nlinarith only [hB1, hd0]
    linarith only [h1, h2, hB0]
  have hfinal : 4 * Real.log (1 - p + p * Real.cosh t) * Real.log ((1 + r) / (1 - r)) ≤
      (2 * L + y) ^ 2 * (1 + c * p) * r := by
    calc 4 * Real.log (1 - p + p * Real.cosh t) * Real.log ((1 + r) / (1 - r))
        ≤ 4 * (L + y - b + U) * (L + b - q) := by nlinarith only [hF1, hF2, hlogA_nn, hlogr_nn]
      _ ≤ (2 * L + y) ^ 2 * (1 + delta) := by linarith only [hQ_nn]
      _ ≤ (2 * L + y) ^ 2 * ((1 + c * p) * r) :=
          mul_le_mul_of_nonneg_left hcpr_ge (sq_nonneg _)
      _ = (2 * L + y) ^ 2 * (1 + c * p) * r := by ring
  simpa [ht_eq] using hfinal

/-! ## Section 4: Case 3 (`0 < p ≤ 1/6` and `0 < t < 2 * log(1/p)`) -/

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma K_pos {t : ℝ} (ht : 0 < t) :
    0 < (t / 2) * Real.sinh (2 * t) - Real.cosh (2 * t) + 1 + t ^ 2 := by
  let K3 : ℝ → ℝ := fun x => 4 * x * Real.cosh (2 * x) - 2 * Real.sinh (2 * x)
  let K2 : ℝ → ℝ := fun x => 2 * x * Real.sinh (2 * x) - 2 * Real.cosh (2 * x) + 2
  let K1 : ℝ → ℝ := fun x => x * Real.cosh (2 * x) - (3 / 2) * Real.sinh (2 * x) + 2 * x
  let K0 : ℝ → ℝ := fun x => (x / 2) * Real.sinh (2 * x) - Real.cosh (2 * x) + 1 + x ^ 2
  have h2s : ∀ x : ℝ, HasDerivAt (fun s : ℝ => Real.sinh (2 * s)) (2 * Real.cosh (2 * x)) x := fun x =>
    ((Real.hasDerivAt_sinh (2 * x)).comp x ((hasDerivAt_id x).const_mul (2 : ℝ))).congr_deriv (by ring)
  have h2c : ∀ x : ℝ, HasDerivAt (fun s : ℝ => Real.cosh (2 * s)) (2 * Real.sinh (2 * x)) x := fun x =>
    ((Real.hasDerivAt_cosh (2 * x)).comp x ((hasDerivAt_id x).const_mul (2 : ℝ))).congr_deriv (by ring)
  have hd3 : ∀ x : ℝ, HasDerivAt K3 (8 * x * Real.sinh (2 * x)) x := fun x => by
    have ha : HasDerivAt (fun s : ℝ => 4 * s) (4 * 1) x := (hasDerivAt_id x).const_mul (4 : ℝ)
    exact ((ha.mul (h2c x)).sub ((h2s x).const_mul (2 : ℝ))).congr_deriv (by ring)
  have hK3_pos : ∀ x : ℝ, 0 < x → 0 < K3 x := by
    have hsm : StrictMonoOn K3 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (Differentiable.continuous fun x => (hd3 x).differentiableAt).continuousOn
        fun x hx => by
          rw [interior_Ici, Set.mem_Ioi] at hx
          rw [(hd3 x).deriv]
          have hs := sinh_pos_of_pos (show 0 < 2 * x by linarith)
          positivity
    intro x hx
    have h0 : K3 0 = 0 := by simp [K3]
    rw [← h0]
    exact hsm (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hx) hx
  have hd2 : ∀ x : ℝ, HasDerivAt K2 (K3 x) x := fun x => by
    have ha : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) x := (hasDerivAt_id x).const_mul (2 : ℝ)
    exact (((ha.mul (h2s x)).sub ((h2c x).const_mul (2 : ℝ))).add
      (hasDerivAt_const x (2 : ℝ))).congr_deriv (by unfold K3; ring)
  have hK2_pos : ∀ x : ℝ, 0 < x → 0 < K2 x := by
    have hsm : StrictMonoOn K2 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (Differentiable.continuous fun x => (hd2 x).differentiableAt).continuousOn
        fun x hx => by
          rw [interior_Ici, Set.mem_Ioi] at hx
          rw [(hd2 x).deriv]
          exact hK3_pos x hx
    intro x hx
    have h0 : K2 0 = 0 := by simp [K2]
    rw [← h0]
    exact hsm (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hx) hx
  have hd1 : ∀ x : ℝ, HasDerivAt K1 (K2 x) x := fun x => by
    have h := (((hasDerivAt_id x).mul (h2c x)).sub ((h2s x).const_mul ((3 : ℝ) / 2))).add
      ((hasDerivAt_id x).const_mul (2 : ℝ))
    exact h.congr_deriv (by dsimp only [K2, id_eq]; ring)
  have hK1_pos : ∀ x : ℝ, 0 < x → 0 < K1 x := by
    have hsm : StrictMonoOn K1 (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0)
        (Differentiable.continuous fun x => (hd1 x).differentiableAt).continuousOn
        fun x hx => by
          rw [interior_Ici, Set.mem_Ioi] at hx
          rw [(hd1 x).deriv]
          exact hK2_pos x hx
    intro x hx
    have h0 : K1 0 = 0 := by simp [K1]
    rw [← h0]
    exact hsm (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hx) hx
  have hd0 : ∀ x : ℝ, HasDerivAt K0 (K1 x) x := fun x => by
    have ha : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) x := (hasDerivAt_id x).div_const (2 : ℝ)
    have h := (((ha.mul (h2s x)).sub (h2c x)).add (hasDerivAt_const x (1 : ℝ))).add
      (by simpa using hasDerivAt_pow 2 x)
    exact h.congr_deriv (by unfold K1; ring)
  have hsm0 : StrictMonoOn K0 (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Differentiable.continuous fun x => (hd0 x).differentiableAt).continuousOn
      fun x hx => by
        rw [interior_Ici, Set.mem_Ioi] at hx
        rw [(hd0 x).deriv]
        exact hK1_pos x hx
  have h0 : K0 0 = 0 := by simp [K0]
  rw [← h0]
  exact hsm0 (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt ht) ht

private lemma sinh_mul_cosh_sub_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.sinh x * Real.cosh x - x := by
  let f : ℝ → ℝ := fun s => Real.sinh s * Real.cosh s - s
  have hdf : ∀ s : ℝ, HasDerivAt f (2 * Real.sinh s ^ 2) s := fun s => by
    have h := ((Real.hasDerivAt_sinh s).mul (Real.hasDerivAt_cosh s)).sub (hasDerivAt_id s)
    have hid : Real.cosh s ^ 2 - Real.sinh s ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq s
    exact h.congr_deriv (by linear_combination hid)
  have hsm : StrictMonoOn f (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Differentiable.continuous fun s => (hdf s).differentiableAt).continuousOn
      fun s hs => by
        rw [interior_Ici, Set.mem_Ioi] at hs
        rw [(hdf s).deriv]
        have := sinh_pos_of_pos hs
        positivity
  have h0 : f 0 = 0 := by simp [f]
  rw [← h0]
  exact hsm (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt hx) hx

private noncomputable def psi (t : ℝ) : ℝ :=
  (t * Real.cosh t - Real.sinh t) / (Real.sinh t * Real.cosh t - t)

private lemma psi_strictAntiOn : StrictAntiOn psi (Set.Ioi 0) := by
  have hd : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt psi
        (-(Real.sinh t * ((t / 2) * Real.sinh (2 * t) - Real.cosh (2 * t) + 1 + t ^ 2)) /
          (Real.sinh t * Real.cosh t - t) ^ 2) t := by
    intro t ht
    have hden_pos : 0 < Real.sinh t * Real.cosh t - t := sinh_mul_cosh_sub_pos ht
    have hnum_d : HasDerivAt (fun s : ℝ => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t :=
      (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)).congr_deriv
        (by dsimp only [id_eq]; ring)
    have hden_d : HasDerivAt (fun s : ℝ => Real.sinh s * Real.cosh s - s) (2 * Real.sinh t ^ 2) t := by
      have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      exact (((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).sub
        (hasDerivAt_id t)).congr_deriv (by linear_combination hid)
    refine (hnum_d.div hden_d (ne_of_gt hden_pos)).congr_deriv ?_
    have hs2 : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := by
      rw [two_mul, Real.sinh_add]; ring
    have hc2 : Real.cosh (2 * t) = Real.cosh t ^ 2 + Real.sinh t ^ 2 := by
      rw [two_mul, Real.cosh_add]; ring
    have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    rw [hs2, hc2]
    congr 1
    linear_combination -Real.sinh t * hid
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi, Set.mem_Ioi] at ht
    rw [(hd t ht).deriv]
    have hs : 0 < Real.sinh t := sinh_pos_of_pos ht
    have hK : 0 < (t / 2) * Real.sinh (2 * t) - Real.cosh (2 * t) + 1 + t ^ 2 := K_pos ht
    have hden : 0 < (Real.sinh t * Real.cosh t - t) ^ 2 :=
      sq_pos_of_pos (sinh_mul_cosh_sub_pos ht)
    exact div_neg_of_neg_of_pos (by nlinarith only [hs, hK]) hden

private lemma p_mul_log_inv_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 6) :
    p * Real.log (1 / p) ≤ (1 / 6) * Real.log 6 := by
  let f : ℝ → ℝ := fun x => x * (-Real.log x)
  have hf_d : ∀ x ∈ Set.Icc p (1 / 6), HasDerivAt f (-Real.log x - 1) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hp0 hx.1
    refine ((hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx0)).neg).congr_deriv ?_
    have hne : x ≠ 0 := ne_of_gt hx0
    dsimp only [id_eq, Pi.neg_apply]
    field_simp; ring
  have hmono : MonotoneOn f (Set.Icc p (1 / 6)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p (1 / 6))
    · exact fun x hx => (hf_d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ∈ Set.Icc p (1 / 6) := interior_subset hx
      rw [(hf_d x hxm).deriv]
      have hx0 : 0 < x := lt_of_lt_of_le hp0 hxm.1
      have hlog6 : Real.log 6 ≤ -Real.log x := by
        rw [← Real.log_inv]
        apply Real.log_le_log (by norm_num)
        rw [le_inv_comm₀ (by norm_num) hx0]
        linarith [hxm.2]
      linarith [log_six_bounds.1]
  have hle := hmono ⟨le_rfl, hp1⟩ ⟨hp1, le_rfl⟩ hp1
  have h1 : f p = p * Real.log (1 / p) := by
    unfold f; rw [one_div, Real.log_inv]
  have h2 : f (1 / 6) = (1 / 6) * Real.log 6 := by
    unfold f; rw [one_div, Real.log_inv]; ring
  linarith

private lemma h_endpoint_nonneg {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 6) :
    let t := 2 * Real.log (1 / p)
    0 ≤ t * (p * Real.sinh t) / (1 - p + p * Real.cosh t) -
      2 * Real.log (1 - p + p * Real.cosh t) := by
  intro t
  have hexp_t : Real.exp t = 1 / p ^ 2 := by
    unfold t
    rw [show 2 * Real.log (1 / p) = ((2 : ℕ) : ℝ) * Real.log (1 / p) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow, ← one_div]
  have hpne : p ≠ 0 := ne_of_gt hp0
  set u : ℝ := 2 * p * (1 - p) + p ^ 4
  have hu0 : 0 ≤ u := by unfold u; nlinarith only [hp0, hp1, sq_nonneg p]
  have hu_le : u ≤ 28 / 100 := by
    unfold u
    have hp4 : p ^ 4 ≤ (1 / 6 : ℝ) ^ 4 := by
      have hp2 : p ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by nlinarith only [hp0, hp1]
      nlinarith only [hp2, sq_nonneg p]
    nlinarith only [hp0, hp1, hp4, sq_nonneg (p - 1 / 6)]
  have hA : 1 - p + p * Real.cosh t = (1 + u) / (2 * p) := by
    rw [Real.cosh_eq, Real.exp_neg, hexp_t]
    unfold u; field_simp; ring
  have hAp : p * Real.sinh t = (1 - p ^ 4) / (2 * p) := by
    rw [Real.sinh_eq, Real.exp_neg, hexp_t]
    field_simp
  have hlogA : Real.log (1 - p + p * Real.cosh t) =
      Real.log (1 / p) - Real.log 2 + Real.log (1 + u) := by
    rw [hA, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) hpne, one_div, Real.log_inv]
    ring
  have hratio : (p * Real.sinh t) / (1 - p + p * Real.cosh t) = (1 - p ^ 4) / (1 + u) := by
    rw [hA, hAp]
    have h1u : 1 + u ≠ 0 := by linarith only [hu0]
    field_simp
  have hrew : t * (p * Real.sinh t) / (1 - p + p * Real.cosh t) -
      2 * Real.log (1 - p + p * Real.cosh t) =
      2 * (Real.log 2 - Real.log (1 + u) -
        (2 * (1 - p + p ^ 3) / (1 + u)) * (p * Real.log (1 / p))) := by
    rw [mul_div_assoc, hratio, hlogA]
    dsimp only [t]
    have h1u : 1 + u ≠ 0 := by linarith only [hu0]
    have hu_def : u = 2 * p * (1 - p) + p ^ 4 := rfl
    have hfac : (1 - p ^ 4) / (1 + u) - 1 = -(2 * (1 - p + p ^ 3) * p) / (1 + u) := by
      field_simp
      rw [hu_def]; ring
    linear_combination 2 * Real.log (1 / p) * hfac
  rw [hrew]
  have hlog2_lo : (69 / 100 : ℝ) ≤ Real.log 2 := by linarith only [log_two_bounds.1]
  have hlog1u : Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := log_one_add_le_cubic hu0
  have hplog : p * Real.log (1 / p) ≤ 30 / 100 := by
    have h1 := p_mul_log_inv_le hp0 hp1
    linarith only [h1, log_six_bounds.2]
  have hcoef_nn : 0 ≤ 2 * (1 - p + p ^ 3) / (1 + u) := by
    have h1 : 0 ≤ 1 - p + p ^ 3 := by nlinarith only [hp0, hp1, sq_nonneg p]
    positivity
  have h1p3 : 1 - p + p ^ 3 ≤ 1 - (48 / 100) * u := by
    have hu_le_2p : u ≤ 2 * p := by
      unfold u
      have h1 : p ^ 2 ≤ 2 := by nlinarith only [hp0, hp1]
      nlinarith only [h1, sq_nonneg p]
    have hp3_le : p ^ 3 ≤ p / 36 := by
      have hp2 : p ^ 2 ≤ 1 / 36 := by nlinarith only [hp0, hp1]
      nlinarith only [hp0, hp2]
    linarith only [hu_le_2p, hp3_le, hp0]
  have hterm_le : (2 * (1 - p + p ^ 3) / (1 + u)) * (p * Real.log (1 / p)) ≤
      (60 / 100) * (1 - (48 / 100) * u) / (1 + u) := by
    calc (2 * (1 - p + p ^ 3) / (1 + u)) * (p * Real.log (1 / p))
        ≤ (2 * (1 - p + p ^ 3) / (1 + u)) * (30 / 100) :=
          mul_le_mul_of_nonneg_left hplog hcoef_nn
      _ = (60 / 100) * (1 - p + p ^ 3) / (1 + u) := by ring
      _ ≤ (60 / 100) * (1 - (48 / 100) * u) / (1 + u) :=
          div_le_div_of_nonneg_right (by linarith only [h1p3]) (by linarith only [hu0])
  have hpoly : (60 / 100 : ℝ) * (1 - (48 / 100) * u) ≤
      ((69 / 100) - (u - u ^ 2 / 2 + u ^ 3 / 3)) * (1 + u) := by
    have hexp :
        ((69 / 100 : ℝ) - (u - u ^ 2 / 2 + u ^ 3 / 3)) * (1 + u) -
          (60 / 100) * (1 - (48 / 100) * u) =
        (9 / 100 : ℝ) - (22 / 1000) * u - (1 / 2) * u ^ 2 + (1 / 6) * u ^ 3 - (1 / 3) * u ^ 4 := by
      ring
    have hu2 : u ^ 2 ≤ (28 / 100 : ℝ) ^ 2 := by nlinarith only [hu0, hu_le]
    have hu4 : u ^ 4 ≤ (28 / 100 : ℝ) ^ 4 := by nlinarith only [hu2, sq_nonneg u]
    have hu3 : 0 ≤ u ^ 3 := by positivity
    linarith only [hexp, hu_le, hu2, hu3, hu4]
  have hdiv_le : (60 / 100 : ℝ) * (1 - (48 / 100) * u) / (1 + u) ≤
      (69 / 100) - (u - u ^ 2 / 2 + u ^ 3 / 3) :=
    (div_le_iff₀ (by linarith only [hu0])).mpr hpoly
  linarith only [hlog2_lo, hlog1u, hterm_le, hdiv_le]

private lemma main_case3 {p t : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 6) (ht0 : 0 < t)
    (hs_lt : p ^ 2 * Real.exp t < 1) :
    4 * Real.log (1 - p + p * Real.cosh t) *
      Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  set tmax : ℝ := 2 * Real.log (1 / p)
  have htmax_pos : 0 < tmax := by
    unfold tmax
    have h1p : 1 < 1 / p := by rw [one_lt_div hp0]; linarith
    have := Real.log_pos h1p
    linarith
  have ht_lt_max : t < tmax := by
    unfold tmax
    have h1 : Real.exp t < 1 / p ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hp0)]; linarith
    have h2 : t < Real.log (1 / p ^ 2) := by
      rw [← Real.log_exp t]; exact Real.log_lt_log (Real.exp_pos t) h1
    have h3 : Real.log (1 / p ^ 2) = 2 * Real.log (1 / p) := by
      rw [one_div, one_div, Real.log_inv, Real.log_pow, Real.log_inv]; push_cast; ring
    linarith
  let A : ℝ → ℝ := fun x => 1 - p + p * Real.cosh x
  have hA_pos : ∀ x : ℝ, 0 < A x := fun x => by
    unfold A; nlinarith only [hp0, hp1, Real.one_le_cosh x]
  have hA_d : ∀ x : ℝ, HasDerivAt A (p * Real.sinh x) x := fun x =>
    ((hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_cosh x).const_mul p)).congr_deriv (by ring)
  have hAp_d : ∀ x : ℝ, HasDerivAt (fun s => p * Real.sinh s) (p * Real.cosh x) x := fun x =>
    (Real.hasDerivAt_sinh x).const_mul p
  let h : ℝ → ℝ := fun x => x * (p * Real.sinh x) / A x - 2 * Real.log (A x)
  have hh_d : ∀ x : ℝ, HasDerivAt h
      (p * ((1 - p) * (x * Real.cosh x - Real.sinh x) -
          p * (Real.sinh x * Real.cosh x - x)) / A x ^ 2) x := by
    intro x
    have hnum_d : HasDerivAt (fun s => s * (p * Real.sinh s))
        (1 * (p * Real.sinh x) + x * (p * Real.cosh x)) x :=
      (hasDerivAt_id x).mul (hAp_d x)
    have hq := hnum_d.div (hA_d x) (ne_of_gt (hA_pos x))
    have hlog := ((hA_d x).log (ne_of_gt (hA_pos x))).const_mul (2 : ℝ)
    refine (hq.sub hlog).congr_deriv ?_
    have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hAne : A x ≠ 0 := ne_of_gt (hA_pos x)
    field_simp
    unfold A
    linear_combination p * x * hid
  have hh_cont : Continuous h :=
    Differentiable.continuous fun x => (hh_d x).differentiableAt
  have hh_nonneg : ∀ x ∈ Set.Icc (0 : ℝ) tmax, 0 ≤ h x := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) tmax) := isCompact_Icc
    have hne : (Set.Icc (0 : ℝ) tmax).Nonempty := ⟨0, le_rfl, le_of_lt htmax_pos⟩
    rcases hcomp.exists_isMinOn hne hh_cont.continuousOn with ⟨xm, hxm_mem, hxm_min⟩
    intro x hx
    suffices h0 : 0 ≤ h xm from le_trans h0 (hxm_min hx)
    by_contra hneg
    push Not at hneg
    have hh0 : h 0 = 0 := by simp [h, A]
    have hhtmax : 0 ≤ h tmax := h_endpoint_nonneg hp0 hp1
    have hxm_pos : 0 < xm := by
      rcases hxm_mem.1.eq_or_lt with hEq | hlt
      · rw [← hEq, hh0] at hneg; linarith
      · exact hlt
    have hxm_lt : xm < tmax := by
      rcases hxm_mem.2.eq_or_lt with hEq | hlt
      · rw [hEq] at hneg; linarith
      · exact hlt
    have hloc : IsLocalMin h xm :=
      hxm_min.isLocalMin (Icc_mem_nhds hxm_pos hxm_lt)
    have hderiv0 : deriv h xm = 0 := hloc.deriv_eq_zero
    rw [(hh_d xm).deriv] at hderiv0
    have hnum0 : (1 - p) * (xm * Real.cosh xm - Real.sinh xm) -
        p * (Real.sinh xm * Real.cosh xm - xm) = 0 := by
      have hA2 : A xm ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (hA_pos xm))
      have hpne : p ≠ 0 := ne_of_gt hp0
      have h1 : p * ((1 - p) * (xm * Real.cosh xm - Real.sinh xm) -
          p * (Real.sinh xm * Real.cosh xm - xm)) = 0 := (div_eq_zero_iff.mp hderiv0).resolve_right hA2
      exact (mul_eq_zero.mp h1).resolve_left hpne
    have hpsi_xm : psi xm = p / (1 - p) := by
      unfold psi
      have hden : Real.sinh xm * Real.cosh xm - xm ≠ 0 := ne_of_gt (sinh_mul_cosh_sub_pos hxm_pos)
      have h1p : 1 - p ≠ 0 := by linarith
      rw [div_eq_div_iff hden h1p]
      linarith
    have hanti : StrictAntiOn h (Set.Icc xm tmax) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc xm tmax) hh_cont.continuousOn
      intro y hy
      rw [interior_Icc] at hy
      rw [(hh_d y).deriv]
      have hy_pos : 0 < y := lt_trans hxm_pos hy.1
      have hpsi_lt : psi y < p / (1 - p) := by
        rw [← hpsi_xm]
        exact psi_strictAntiOn hxm_pos hy_pos hy.1
      have hden_pos : 0 < Real.sinh y * Real.cosh y - y := sinh_mul_cosh_sub_pos hy_pos
      have h1p_pos : 0 < 1 - p := by linarith
      have hnum_neg : (1 - p) * (y * Real.cosh y - Real.sinh y) -
          p * (Real.sinh y * Real.cosh y - y) < 0 := by
        unfold psi at hpsi_lt
        rw [div_lt_div_iff₀ hden_pos h1p_pos] at hpsi_lt
        linarith
      exact div_neg_of_neg_of_pos (by nlinarith only [hp0, hnum_neg]) (sq_pos_of_pos (hA_pos y))
    have hlt_end : h tmax < h xm := hanti ⟨le_rfl, le_of_lt hxm_lt⟩ ⟨le_of_lt hxm_lt, le_rfl⟩ hxm_lt
    linarith
  let F : ℝ → ℝ := fun x => Real.log (A x) / x ^ 2
  have hF_d : ∀ x ∈ Set.Icc t tmax, HasDerivAt F (h x / x ^ 3) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ht0 hx.1
    have hlog_d := (hA_d x).log (ne_of_gt (hA_pos x))
    have hsq_d : HasDerivAt (fun s : ℝ => s ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine (hlog_d.div hsq_d (ne_of_gt (sq_pos_of_pos hx0))).congr_deriv ?_
    unfold h
    have hxne : x ≠ 0 := ne_of_gt hx0
    have hAne : A x ≠ 0 := ne_of_gt (hA_pos x)
    field_simp
  have hF_mono : MonotoneOn F (Set.Icc t tmax) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc t tmax)
    · exact fun x hx => (hF_d x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF_d x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm : x ∈ Set.Icc t tmax := interior_subset hx
      rw [(hF_d x hxm).deriv]
      have hx0 : 0 < x := lt_of_lt_of_le ht0 hxm.1
      have hhn : 0 ≤ h x := hh_nonneg x ⟨le_of_lt hx0, hxm.2⟩
      positivity
  have hF_le : F t ≤ F tmax := hF_mono ⟨le_rfl, le_of_lt ht_lt_max⟩ ⟨le_of_lt ht_lt_max, le_rfl⟩ (le_of_lt ht_lt_max)
  have hs_max : p ^ 2 * Real.exp tmax = 1 := by
    unfold tmax
    rw [show 2 * Real.log (1 / p) = ((2 : ℕ) : ℝ) * Real.log (1 / p) by norm_num,
      Real.exp_nat_mul, Real.exp_log (by positivity), one_div, inv_pow]
    have hpne : p ≠ 0 := ne_of_gt hp0
    field_simp
  have hend := subcase_2b hp0 hp1 (by rw [hs_max]) (by rw [hs_max]; norm_num)
  have hr_pos : 0 < Real.sqrt (1 - 2 * p) := Real.sqrt_pos.mpr (by linarith)
  have hr_lt1 : Real.sqrt (1 - 2 * p) < 1 := by
    have hsq : Real.sqrt (1 - 2 * p) ^ 2 = 1 - 2 * p := Real.sq_sqrt (by linarith)
    nlinarith only [hsq, hr_pos, hp0]
  have hlogr_nn : 0 ≤ Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) := by
    apply Real.log_nonneg; rw [one_le_div (by linarith)]; linarith
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
  have htm2 : 0 < tmax ^ 2 := sq_pos_of_pos htmax_pos
  have hstep : 4 * F t * Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      (1 + c * p) * Real.sqrt (1 - 2 * p) := by
    calc 4 * F t * Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p)))
        ≤ 4 * F tmax * Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) := by
          nlinarith only [hF_le, hlogr_nn]
      _ = (4 * Real.log (1 - p + p * Real.cosh tmax) *
            Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p)))) / tmax ^ 2 := by
          unfold F A; ring
      _ ≤ (tmax ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p)) / tmax ^ 2 :=
          div_le_div_of_nonneg_right hend (le_of_lt htm2)
      _ = (1 + c * p) * Real.sqrt (1 - 2 * p) := by
          have hne : tmax ^ 2 ≠ 0 := ne_of_gt htm2
          field_simp
  have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt ht2)
  have hLHS_eq : t ^ 2 * (4 * F t * Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p)))) =
      4 * Real.log (1 - p + p * Real.cosh t) *
        Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) := by
    unfold F A
    have hne : t ^ 2 ≠ 0 := ne_of_gt ht2
    field_simp
  linarith only [hmul, hLHS_eq]

/-! ## Section 5: Assemble all cases -/

private lemma main_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) {t : ℝ} (ht : 0 < t) :
    4 * Real.log (1 - p + p * Real.cosh t) *
      Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  by_cases hp6 : 1 / 6 ≤ p
  · exact main_case1 hp6 hp1
  · push Not at hp6
    by_cases hs1 : p ^ 2 * Real.exp t < 1
    · exact main_case3 hp0 (le_of_lt hp6) ht hs1
    · push Not at hs1
      by_cases hs2 : p ^ 2 * Real.exp t ≤ 2
      · exact subcase_2b hp0 (le_of_lt hp6) hs1 hs2
      · push Not at hs2
        exact subcase_2a hp0 (le_of_lt hp6) ht (le_of_lt hs2)

private lemma main_proof (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 3) (t : ℝ) :
    4 * Real.log (1 - p + p * Real.cosh t) *
      Real.log ((1 + Real.sqrt (1 - 2 * p)) / (1 - Real.sqrt (1 - 2 * p))) ≤
      t ^ 2 * (1 + c * p) * Real.sqrt (1 - 2 * p) := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h := main_pos hp0 hp1 (neg_pos.mpr ht_neg)
    simpa [Real.cosh_neg, neg_sq] using h
  · simp
  · exact main_pos hp0 hp1 ht_pos

end OMA.P_mo_451831

theorem OMA.solution : type_of% @OMA.S_mo_451831.main :=
  OMA.P_mo_451831.main_proof
