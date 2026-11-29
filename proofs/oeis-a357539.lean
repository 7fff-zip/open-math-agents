import OMAStatements.S_oeis_a357539
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

namespace OeisA357539Proof

open Filter Finset Real

/-! ### Part 1: Existence and basic properties of `w = LambertW(1)` -/

private lemma exists_lambertW1 :
    ∃ w : ℝ, (1 / 2 : ℝ) ≤ w ∧ w ≤ 1 ∧ w * Real.exp w = 1 := by
  have hcont : ContinuousOn (fun x : ℝ => x * Real.exp x) (Set.Icc (1 / 2) 1) :=
    continuousOn_id.mul Real.continuous_exp.continuousOn
  have hlo : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
    have hsq : ((1 / 2 : ℝ) * Real.exp (1 / 2)) ^ 2 ≤ 1 ^ 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      have he4 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      nlinarith
    have hnn : 0 ≤ (1 / 2 : ℝ) * Real.exp (1 / 2) := by positivity
    nlinarith
  have hhi : (1 : ℝ) ≤ (1 : ℝ) * Real.exp 1 := by
    have : (1 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc ((1 / 2 : ℝ) * Real.exp (1 / 2)) ((1 : ℝ) * Real.exp 1) :=
    ⟨hlo, hhi⟩
  obtain ⟨w, ⟨hw1, hw2⟩, hweq⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont hmem
  exact ⟨w, hw1, hw2, hweq⟩

private lemma log_lambertW1 {w : ℝ} (hw0 : 0 < w) (hw : w * Real.exp w = 1) :
    Real.log w = -w := by
  have h1 : Real.log (w * Real.exp w) = 0 := by rw [hw, Real.log_one]
  rw [Real.log_mul hw0.ne' (Real.exp_pos w).ne', Real.log_exp] at h1
  linarith

/-! ### Part 2: Explicit coefficient formula for `a(n) / n!` -/

private lemma coeff_X_mul_exp_pow (n T : ℕ) :
    PowerSeries.coeff n ((PowerSeries.X * PowerSeries.exp ℚ) ^ T) =
      if T ≤ n then (T : ℚ) ^ (n - T) / ((n - T).factorial : ℚ) else 0 := by
  rw [mul_pow, PowerSeries.exp_pow_eq_rescale_exp, mul_comm, PowerSeries.coeff_mul_X_pow']
  split_ifs with hle
  · rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    simp [div_eq_mul_inv]
  · rfl

private lemma a_div_factorial_eq (n : ℕ) :
    (OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ) =
      ∑ k ∈ Finset.range (n + 1),
        if k * (k + 1) / 2 ≤ n then
          ((k * (k + 1) / 2 : ℕ) : ℝ) ^ (n - k * (k + 1) / 2) /
            ((n - k * (k + 1) / 2).factorial : ℝ)
        else 0 := by
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [OMA.S_oeis_a357539.a]
  push_cast
  rw [mul_div_cancel_left₀ _ hfac]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_X_mul_exp_pow]
  split_ifs <;> push_cast <;> rfl

/-! ### Part 3: Elementary factorial bounds `((m/e)^m ≤ m! ≤ e * m * (m/e)^m)` -/

private lemma factorial_ge (m : ℕ) :
    ((m : ℝ) / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
  have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_add_one m))
  have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (Real.exp 1) ^ m := by
    have hexp : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    linarith
  rw [div_pow, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))] at hle
  linarith

private lemma exp_one_le_one_add_inv_pow (m : ℕ) (hm : 1 ≤ m) :
    Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hlog : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hm0 hm1)
  have hneg : -Real.log (((m : ℝ) + 1) / (m : ℝ)) = Real.log ((m : ℝ) / ((m : ℝ) + 1)) := by
    rw [← Real.log_inv, inv_div]
  have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
    field_simp [hm1.ne']
    ring
  have hlog_ge : 1 ≤ ((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
    have h1 : 1 / ((m : ℝ) + 1) ≤ Real.log (((m : ℝ) + 1) / (m : ℝ)) := by
      rw [← hneg, hsub] at hlog; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 hm1.le
    have hcancel : ((m : ℝ) + 1) * (1 / ((m : ℝ) + 1)) = 1 := by field_simp [hm1.ne']
    linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_ge
  have hrhs : Real.exp (((m : ℝ) + 1) * Real.log (((m : ℝ) + 1) / (m : ℝ))) =
      (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ^ (m + 1) := by
    rw [show ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log (div_pos (by positivity) hm0)]
  rwa [hrhs] at hexp_le

private lemma factorial_le (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one, pow_one]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      field_simp [he]
      exact le_rfl
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hkey : (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m ≤
          (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        have hstep := exp_one_le_one_add_inv_pow m hm1
        rw [div_pow, div_pow, le_div_iff₀ (pow_pos hepos (m + 1))]
        rw [div_pow, le_div_iff₀ (pow_pos hmpos (m + 1))] at hstep
        have h1 : (m : ℝ) * ((m : ℝ) ^ m / Real.exp 1 ^ m) * Real.exp 1 ^ (m + 1) =
            Real.exp 1 * (m : ℝ) ^ (m + 1) := by
          rw [pow_succ (Real.exp 1) m, pow_succ (m : ℝ) m]
          field_simp [(pow_pos hepos m).ne']
        rw [h1]
        exact hstep
      have hmul := mul_le_mul_of_nonneg_left hih (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_left hkey (by positivity : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.exp 1)
      linarith

/-! ### Part 4: Pointwise upper bound `t^(n-t)/(n-t)! ≤ (1/w)^n` -/

private lemma term_le_inv_w_pow {w : ℝ} (hw0 : 0 < w) (hw : w * Real.exp w = 1)
    (n t : ℕ) (ht : t ≤ n) :
    ((t : ℝ) ^ (n - t)) / ((n - t).factorial : ℝ) ≤ (1 / w) ^ n := by
  have hw_lt1 : w < 1 := by
    have h1 : 1 < Real.exp w := Real.one_lt_exp_iff.mpr hw0
    nlinarith
  have h1w : (1 : ℝ) ≤ 1 / w := by
    rw [one_le_div hw0]; exact hw_lt1.le
  by_cases ht0 : t = 0
  · subst ht0
    by_cases hn0 : n = 0
    · subst hn0; simp
    · simp only [Nat.cast_zero, Nat.sub_zero, zero_pow hn0, zero_div]
      positivity
  · by_cases htn : t = n
    · subst htn
      simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      exact one_le_pow₀ h1w
    · have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
      have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t)
      have hn_eq : ((n - t : ℕ) : ℝ) + (t : ℝ) = (n : ℝ) := by
        rw [← Nat.cast_add, Nat.sub_add_cancel ht]
      set u : ℝ := ((n - t : ℕ) : ℝ) / (t : ℝ)
      have hu_pos : 0 < u := div_pos hnt_pos htpos
      have hfac := factorial_ge (n - t)
      have h1 : (t : ℝ) ^ (n - t) / ((n - t).factorial : ℝ) ≤ (Real.exp 1 / u) ^ (n - t) := by
        have hden : (0 : ℝ) < (((n - t : ℕ) : ℝ) / Real.exp 1) ^ (n - t) := by positivity
        calc
          (t : ℝ) ^ (n - t) / ((n - t).factorial : ℝ)
            ≤ (t : ℝ) ^ (n - t) / (((n - t : ℕ) : ℝ) / Real.exp 1) ^ (n - t) :=
              div_le_div_of_nonneg_left (by positivity) hden hfac
          _ = (Real.exp 1 / u) ^ (n - t) := by
              rw [← div_pow]
              congr 1
              dsimp only [u]
              field_simp [htpos.ne', hnt_pos.ne', (Real.exp_pos 1).ne']
      -- Compare logs: (n - t) * (1 - log u) ≤ n * w
      have hlog_cmp : ((n - t : ℕ) : ℝ) * (1 - Real.log u) ≤ (n : ℝ) * w := by
        have hlogw : Real.log w = -w := log_lambertW1 hw0 hw
        have hlog_ineq : Real.log (w / u) ≤ w / u - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hw0 hu_pos)
        rw [Real.log_div hw0.ne' hu_pos.ne', hlogw] at hlog_ineq
        have hmul := mul_le_mul_of_nonneg_left hlog_ineq hu_pos.le
        have hcancel : u * (w / u - 1) = w - u := by field_simp [hu_pos.ne']
        rw [hcancel] at hmul
        have hu_ineq : u * (1 - Real.log u) ≤ (1 + u) * w := by linarith
        have hscale := mul_le_mul_of_nonneg_left hu_ineq htpos.le
        have hL : (t : ℝ) * (u * (1 - Real.log u)) = ((n - t : ℕ) : ℝ) * (1 - Real.log u) := by
          dsimp only [u]; field_simp [htpos.ne']
        have hR : (t : ℝ) * ((1 + u) * w) = (n : ℝ) * w := by
          have : (t : ℝ) * (1 + u) = (n : ℝ) := by
            dsimp only [u]; field_simp [htpos.ne']; linarith
          rw [← mul_assoc, this]
        linarith
      have h2 : (Real.exp 1 / u) ^ (n - t) ≤ (1 / w) ^ n := by
        have hL : Real.exp (((n - t : ℕ) : ℝ) * (1 - Real.log u)) = (Real.exp 1 / u) ^ (n - t) := by
          rw [Real.exp_nat_mul, Real.exp_sub, Real.exp_log hu_pos]
        have hR : Real.exp ((n : ℝ) * w) = (1 / w) ^ n := by
          rw [Real.exp_nat_mul]
          congr 1
          field_simp [hw0.ne']
          linarith
        rw [← hL, ← hR]
        exact Real.exp_le_exp.mpr hlog_cmp
      exact h1.trans h2

/-! ### Part 5: Auxiliary limit `(c * n + d)^(1/n) → 1` and squeeze theorem -/

private lemma tendsto_log_div_self :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
    simp [Real.rpow_one]
  exact h2.comp tendsto_natCast_atTop_atTop

private lemma tendsto_linear_root_one (c d : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => (c * (n : ℝ) + d) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  have hlog_div : Tendsto (fun n : ℕ => Real.log (c * (n : ℝ) + d) / (n : ℝ)) atTop (nhds 0) := by
    have hsplit : ∀ᶠ n : ℕ in atTop,
        Real.log (c * (n : ℝ) + d) / (n : ℝ) =
          Real.log (n : ℝ) / (n : ℝ) + Real.log (c + d / (n : ℝ)) / (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (|d| / c) + 2)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hcd : 0 < c + d / (n : ℝ) := by
        have h1 : |d| / c < (n : ℝ) := by
          have : (Nat.ceil (|d| / c) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith [Nat.le_ceil (|d| / c)]
        have h2 : |d| < (n : ℝ) * c := (div_lt_iff₀ hc).mp h1
        have h3 : -|d| ≤ d := neg_abs_le d
        have h4 : 0 < c * (n : ℝ) + d := by linarith
        have h5 : c + d / (n : ℝ) = (c * (n : ℝ) + d) / (n : ℝ) := by field_simp [hn_pos.ne']
        rw [h5]
        exact div_pos h4 hn_pos
      have hmul : c * (n : ℝ) + d = (n : ℝ) * (c + d / (n : ℝ)) := by field_simp [hn_pos.ne']
      rw [hmul, Real.log_mul hn_pos.ne' hcd.ne', add_div]
    have h2 : Tendsto (fun n : ℕ => Real.log (c + d / (n : ℝ)) / (n : ℝ)) atTop (nhds 0) := by
      have hcd_lim : Tendsto (fun n : ℕ => c + d / (n : ℝ)) atTop (nhds c) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := c)).add
            ((tendsto_const_nhds (x := d)).div_atTop tendsto_natCast_atTop_atTop)
      have hlog_lim : Tendsto (fun n : ℕ => Real.log (c + d / (n : ℝ))) atTop (nhds (Real.log c)) :=
        (Real.continuousAt_log hc.ne').tendsto.comp hcd_lim
      exact hlog_lim.div_atTop tendsto_natCast_atTop_atTop
    have hsum := tendsto_log_div_self.add h2
    rw [add_zero] at hsum
    exact hsum.congr' (hsplit.mono fun _ h => h.symm)
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (c * (n : ℝ) + d) / (n : ℝ))) atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hlog_div
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (Nat.ceil (|d| / c) + 2)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < c * (n : ℝ) + d := by
    have h1 : |d| / c < (n : ℝ) := by
      have : (Nat.ceil (|d| / c) : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil (|d| / c)]
    have h2 : |d| < (n : ℝ) * c := (div_lt_iff₀ hc).mp h1
    linarith [neg_abs_le d]
  rw [Real.rpow_def_of_pos hpos, mul_one_div]

private lemma main_proof :
    ∃ w : ℝ, 0 < w ∧ w * Real.exp w = 1 ∧
      Filter.Tendsto
        (fun n : ℕ => ((OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds (1 / w)) := by
  obtain ⟨w, hw_lo, hw_hi, hw⟩ := exists_lambertW1
  have hw0 : 0 < w := by linarith
  have h1pw : 0 < 1 + w := by linarith
  refine ⟨w, hw0, hw, ?_⟩
  -- Upper bound sequence: ((n + 1) ^ (1 / n)) * (1 / w) → 1 / w
  have hupper_tend : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / (n : ℝ)) * (1 / w))
      atTop (nhds (1 / w)) := by
    have h1 : Tendsto (fun n : ℕ => (1 * (n : ℝ) + 1) ^ (1 / (n : ℝ))) atTop (nhds 1) :=
      tendsto_linear_root_one 1 1 one_pos
    simpa only [one_mul] using h1.mul_const (1 / w)
  have hle_upper : ∀ᶠ n : ℕ in atTop,
      ((OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) ≤
        ((n : ℝ) + 1) ^ (1 / (n : ℝ)) * (1 / w) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hsum_nn : 0 ≤ (OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ) := by
      rw [a_div_factorial_eq]
      exact Finset.sum_nonneg fun k _ => by split_ifs <;> positivity
    have hsum_le : (OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ) ≤
        ((n : ℝ) + 1) * (1 / w) ^ n := by
      rw [a_div_factorial_eq]
      calc
        ∑ k ∈ Finset.range (n + 1),
            (if k * (k + 1) / 2 ≤ n then
              ((k * (k + 1) / 2 : ℕ) : ℝ) ^ (n - k * (k + 1) / 2) /
                ((n - k * (k + 1) / 2).factorial : ℝ)
            else 0)
          ≤ ∑ _k ∈ Finset.range (n + 1), (1 / w) ^ n := by
            refine Finset.sum_le_sum fun k _ => ?_
            split_ifs with hle
            · exact term_le_inv_w_pow hw0 hw n _ hle
            · positivity
        _ = ((n : ℝ) + 1) * (1 / w) ^ n := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc
      ((OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ))
        ≤ (((n : ℝ) + 1) * (1 / w) ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow hsum_nn hsum_le (by positivity)
      _ = ((n : ℝ) + 1) ^ (1 / (n : ℝ)) * ((1 / w) ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_natCast]
      _ = ((n : ℝ) + 1) ^ (1 / (n : ℝ)) * (1 / w) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  -- Lower bound sequence via k(n) = ⌊√(2 * n / (1 + w))⌋₊, t(n) = k(n) * (k(n) + 1) / 2
  let kn : ℕ → ℕ := fun n => Nat.floor (Real.sqrt (2 * ((n : ℝ) / (1 + w))))
  let tn : ℕ → ℕ := fun n => kn n * (kn n + 1) / 2
  have htn_cast : ∀ n : ℕ, (tn n : ℝ) = ((kn n : ℝ) * ((kn n : ℝ) + 1)) / 2 := by
    intro n
    have heven : 2 ∣ kn n * (kn n + 1) := (Nat.even_mul_succ_self (kn n)).two_dvd
    have hmul : (tn n : ℝ) * 2 = (kn n : ℝ) * ((kn n : ℝ) + 1) := by
      have : tn n * 2 = kn n * (kn n + 1) := Nat.div_mul_cancel heven
      exact_mod_cast this
    linarith
  -- Show tn(n) / n → 1 / (1 + w)
  have htn_ratio : Tendsto (fun n : ℕ => (tn n : ℝ) / (n : ℝ)) atTop (nhds (1 / (1 + w))) := by
    have hlo_t : Tendsto (fun n : ℕ => 1 / (1 + w) - Real.sqrt (2 / (1 + w)) / Real.sqrt (n : ℝ))
        atTop (nhds (1 / (1 + w))) := by
      have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hsqrt)
    have hhi_t : Tendsto (fun n : ℕ => 1 / (1 + w) + Real.sqrt (2 / (1 + w)) / Real.sqrt (n : ℝ))
        atTop (nhds (1 / (1 + w))) := by
      have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      set s : ℝ := Real.sqrt (2 * ((n : ℝ) / (1 + w)))
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = 2 * ((n : ℝ) / (1 + w)) := Real.sq_sqrt (by positivity)
      have hk_gt : s - 1 < (kn n : ℝ) := Nat.sub_one_lt_floor s
      have hk_ge : 0 ≤ (kn n : ℝ) := Nat.cast_nonneg _
      have hprod : s ^ 2 - s ≤ (kn n : ℝ) * ((kn n : ℝ) + 1) := by nlinarith
      have hdiv : (n : ℝ) / (1 + w) - s / 2 ≤ (tn n : ℝ) := by
        rw [htn_cast]; linarith
      have hs_eq : s / (n : ℝ) = Real.sqrt (2 / (1 + w)) / Real.sqrt (n : ℝ) := by
        have h1 : s = Real.sqrt (2 / (1 + w)) * Real.sqrt (n : ℝ) := by
          dsimp only [s]
          rw [show 2 * ((n : ℝ) / (1 + w)) = (2 / (1 + w)) * (n : ℝ) by ring,
            Real.sqrt_mul (by positivity)]
        rw [h1]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsrpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        field_simp [hsrpos.ne', hn_pos.ne']
        nlinarith
      have h1 : ((n : ℝ) / (1 + w) - s / 2) / (n : ℝ) ≤ (tn n : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hdiv hn_pos.le
      have h2 : ((n : ℝ) / (1 + w) - s / 2) / (n : ℝ) =
          1 / (1 + w) - (s / (n : ℝ)) / 2 := by field_simp [hn_pos.ne']
      rw [h2, hs_eq] at h1
      have : 0 ≤ Real.sqrt (2 / (1 + w)) / Real.sqrt (n : ℝ) := by positivity
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      set s : ℝ := Real.sqrt (2 * ((n : ℝ) / (1 + w)))
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = 2 * ((n : ℝ) / (1 + w)) := Real.sq_sqrt (by positivity)
      have hk_le : (kn n : ℝ) ≤ s := Nat.floor_le hs_nn
      have hprod : (kn n : ℝ) * ((kn n : ℝ) + 1) ≤ s * (s + 1) := by nlinarith
      have hdiv : (tn n : ℝ) ≤ (n : ℝ) / (1 + w) + s / 2 := by
        rw [htn_cast]; linarith
      have hs_eq : s / (n : ℝ) = Real.sqrt (2 / (1 + w)) / Real.sqrt (n : ℝ) := by
        have h1 : s = Real.sqrt (2 / (1 + w)) * Real.sqrt (n : ℝ) := by
          dsimp only [s]
          rw [show 2 * ((n : ℝ) / (1 + w)) = (2 / (1 + w)) * (n : ℝ) by ring,
            Real.sqrt_mul (by positivity)]
        rw [h1]
        have hsqn : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hsrpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        field_simp [hsrpos.ne', hn_pos.ne']
        nlinarith
      have h1 : (tn n : ℝ) / (n : ℝ) ≤ ((n : ℝ) / (1 + w) + s / 2) / (n : ℝ) :=
        div_le_div_of_nonneg_right hdiv hn_pos.le
      have h2 : ((n : ℝ) / (1 + w) + s / 2) / (n : ℝ) =
          1 / (1 + w) + (s / (n : ℝ)) / 2 := by field_simp [hn_pos.ne']
      rw [h2, hs_eq] at h1
      have : 0 ≤ Real.sqrt (2 / (1 + w)) / Real.sqrt (n : ℝ) := by positivity
      linarith
  -- Construct lower bound sequence tending to 1 / w
  let lb : ℕ → ℝ := fun n =>
    ((Real.exp 1 * (n : ℝ)) ^ (1 / (n : ℝ)))⁻¹ *
      (Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ))) ^ (1 - (tn n : ℝ) / (n : ℝ))
  have hlb_tend : Tendsto lb atTop (nhds (1 / w)) := by
    have h1 : Tendsto (fun n : ℕ => ((Real.exp 1 * (n : ℝ) + 0) ^ (1 / (n : ℝ)))⁻¹) atTop (nhds 1⁻¹) :=
      (tendsto_linear_root_one (Real.exp 1) 0 (Real.exp_pos 1)).inv₀ one_ne_zero
    have hbase : Tendsto (fun n : ℕ => Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ)))
        atTop (nhds (Real.exp 1 * (1 / (1 + w)) / (1 - 1 / (1 + w)))) := by
      refine (tendsto_const_nhds.mul htn_ratio).div (tendsto_const_nhds.sub htn_ratio) ?_
      have : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp [h1pw.ne']; ring
      rw [this]
      exact (div_pos hw0 h1pw).ne'
    have hexp : Tendsto (fun n : ℕ => 1 - (tn n : ℝ) / (n : ℝ)) atTop (nhds (1 - 1 / (1 + w))) :=
      tendsto_const_nhds.sub htn_ratio
    have hbase_eq : Real.exp 1 * (1 / (1 + w)) / (1 - 1 / (1 + w)) = Real.exp (1 + w) := by
      have h1' : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp [h1pw.ne']; ring
      rw [h1', Real.exp_add]
      field_simp [h1pw.ne', hw0.ne']
      linarith
    have hexp_eq : 1 - 1 / (1 + w) = w / (1 + w) := by field_simp [h1pw.ne']; ring
    have hpow : Tendsto (fun n : ℕ =>
        (Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ))) ^ (1 - (tn n : ℝ) / (n : ℝ)))
        atTop (nhds (1 / w)) := by
      have hr := hbase.rpow hexp (Or.inl (by rw [hbase_eq]; exact (Real.exp_pos _).ne'))
      have hval : (Real.exp 1 * (1 / (1 + w)) / (1 - 1 / (1 + w))) ^ (1 - 1 / (1 + w)) = 1 / w := by
        rw [hbase_eq, hexp_eq, ← Real.exp_mul,
          show (1 + w) * (w / (1 + w)) = w by field_simp [h1pw.ne']]
        field_simp [hw0.ne']
        linarith
      rwa [hval] at hr
    have hprod := h1.mul hpow
    simpa only [lb, add_zero, inv_one, one_mul] using hprod
  have hlb_le : ∀ᶠ n : ℕ in atTop,
      lb n ≤ ((OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ)) ^ (1 / (n : ℝ)) := by
    have hmid : ∀ᶠ n : ℕ in atTop,
        (1 / (4 * (1 + w)) : ℝ) < (tn n : ℝ) / (n : ℝ) ∧
        (tn n : ℝ) / (n : ℝ) < 1 - w / (2 * (1 + w)) := by
      have hlt1 : (1 / (4 * (1 + w)) : ℝ) < 1 / (1 + w) := by
        rw [div_lt_div_iff₀ (by positivity) h1pw]; linarith
      have hlt2 : 1 / (1 + w) < 1 - w / (2 * (1 + w)) := by
        have : 1 - w / (2 * (1 + w)) - 1 / (1 + w) = w / (2 * (1 + w)) := by
          field_simp [h1pw.ne']; ring
        have : 0 < w / (2 * (1 + w)) := by positivity
        linarith
      exact (htn_ratio.eventually (eventually_gt_nhds hlt1)).and
        (htn_ratio.eventually (eventually_lt_nhds hlt2))
    filter_upwards [hmid, eventually_ge_atTop 10] with n ⟨hlo_r, hhi_r⟩ hn10
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have htn_pos_R : (0 : ℝ) < (tn n : ℝ) := by
      have : 0 < (tn n : ℝ) / (n : ℝ) := lt_trans (by positivity) hlo_r
      exact (div_pos_iff_of_pos_right hn_pos).mp this
    have htn_lt_n_R : (tn n : ℝ) < (n : ℝ) := by
      have hpos_w : 0 < w / (2 * (1 + w)) := by positivity
      have : (tn n : ℝ) / (n : ℝ) < 1 := lt_trans hhi_r (by linarith)
      exact (div_lt_one hn_pos).mp this
    have htn_lt_n : tn n < n := by exact_mod_cast htn_lt_n_R
    have htn_le_n : tn n ≤ n := htn_lt_n.le
    have hkn_le_n : kn n ≤ n := by
      have hsq : (kn n : ℝ) ^ 2 ≤ 2 * ((n : ℝ) / (1 + w)) := by
        have hk := Nat.floor_le (Real.sqrt_nonneg (2 * ((n : ℝ) / (1 + w))))
        have hnn : 0 ≤ (kn n : ℝ) := Nat.cast_nonneg _
        have h1 : (kn n : ℝ) ^ 2 ≤ (Real.sqrt (2 * ((n : ℝ) / (1 + w)))) ^ 2 := by nlinarith
        rwa [Real.sq_sqrt (by positivity)] at h1
      have h2 : 2 * ((n : ℝ) / (1 + w)) ≤ (n : ℝ) ^ 2 := by
        have hn10R : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
        have : 2 * (n : ℝ) ≤ (1 + w) * (n : ℝ) ^ 2 := by nlinarith
        rw [show 2 * ((n : ℝ) / (1 + w)) = (2 * (n : ℝ)) / (1 + w) by ring, div_le_iff₀ h1pw]
        linarith
      have h3 : (kn n : ℝ) ≤ (n : ℝ) := by nlinarith
      exact_mod_cast h3
    have hsingle :
        ((tn n : ℝ) ^ (n - tn n)) / ((n - tn n).factorial : ℝ) ≤
          (OMA.S_oeis_a357539.a n : ℝ) / (Nat.factorial n : ℝ) := by
      rw [a_div_factorial_eq]
      have hmem : kn n ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have h1 := Finset.single_le_sum (f := fun k =>
        if k * (k + 1) / 2 ≤ n then
          ((k * (k + 1) / 2 : ℕ) : ℝ) ^ (n - k * (k + 1) / 2) /
            ((n - k * (k + 1) / 2).factorial : ℝ)
        else 0) (fun k _ => by split_ifs <;> positivity) hmem
      simpa only [tn, if_pos htn_le_n] using h1
    have hnt_ge1 : 1 ≤ n - tn n := by omega
    have hfac := factorial_le (n - tn n) hnt_ge1
    have hnt_R : ((n - tn n : ℕ) : ℝ) = (n : ℝ) - (tn n : ℝ) := by
      rw [Nat.cast_sub htn_le_n]
    have hnt_pos : (0 : ℝ) < (n : ℝ) - (tn n : ℝ) := by linarith
    have hfac_le_en : (Real.exp 1 * ((n - tn n : ℕ) : ℝ)) *
        (((n - tn n : ℕ) : ℝ) / Real.exp 1) ^ (n - tn n) ≤
        (Real.exp 1 * (n : ℝ)) * (((n - tn n : ℕ) : ℝ) / Real.exp 1) ^ (n - tn n) := by
      have hle : ((n - tn n : ℕ) : ℝ) ≤ (n : ℝ) := by rw [hnt_R]; linarith
      have he : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hp : 0 ≤ (((n - tn n : ℕ) : ℝ) / Real.exp 1) ^ (n - tn n) := by positivity
      nlinarith
    have hterm_lb :
        (Real.exp 1 * (n : ℝ))⁻¹ *
          (Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ))) ^ (n - tn n) ≤
        ((tn n : ℝ) ^ (n - tn n)) / ((n - tn n).factorial : ℝ) := by
      have hden_pos : (0 : ℝ) < ((n - tn n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have h1 : ((tn n : ℝ) ^ (n - tn n)) /
          ((Real.exp 1 * (n : ℝ)) * (((n - tn n : ℕ) : ℝ) / Real.exp 1) ^ (n - tn n)) ≤
          ((tn n : ℝ) ^ (n - tn n)) / ((n - tn n).factorial : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (hfac.trans hfac_le_en)
      have heq_base : Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ)) =
          (tn n : ℝ) / (((n - tn n : ℕ) : ℝ) / Real.exp 1) := by
        rw [hnt_R]
        have h1mr : 1 - (tn n : ℝ) / (n : ℝ) = ((n : ℝ) - (tn n : ℝ)) / (n : ℝ) := by
          field_simp [hn_pos.ne']
        rw [h1mr]
        field_simp [hn_pos.ne', hnt_pos.ne', (Real.exp_pos 1).ne']
      have heq_lhs :
          (Real.exp 1 * (n : ℝ))⁻¹ *
            (Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ))) ^ (n - tn n) =
          ((tn n : ℝ) ^ (n - tn n)) /
            ((Real.exp 1 * (n : ℝ)) * (((n - tn n : ℕ) : ℝ) / Real.exp 1) ^ (n - tn n)) := by
        have hnt_nat_pos : (0 : ℝ) < ((n - tn n : ℕ) : ℝ) := by rw [hnt_R]; exact hnt_pos
        rw [heq_base, div_pow]
        field_simp [(Real.exp_pos 1).ne', hn_pos.ne',
          (pow_pos (div_pos hnt_nat_pos (Real.exp_pos 1)) (n - tn n)).ne']
      rwa [heq_lhs]
    have hlb_eq : lb n =
        ((Real.exp 1 * (n : ℝ))⁻¹ *
          (Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ))) ^ (n - tn n)) ^
            (1 / (n : ℝ)) := by
      have hbase_nn : 0 ≤ Real.exp 1 * ((tn n : ℝ) / (n : ℝ)) / (1 - (tn n : ℝ) / (n : ℝ)) := by
        have h1mr : 0 < 1 - (tn n : ℝ) / (n : ℝ) := by
          have : (tn n : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr htn_lt_n_R
          linarith
        positivity
      dsimp only [lb]
      rw [Real.mul_rpow (by positivity) (pow_nonneg hbase_nn _),
        Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
      congr 2
      rw [hnt_R]
      field_simp [hn_pos.ne']
    rw [hlb_eq]
    exact Real.rpow_le_rpow (by
      have h1mr : 0 < 1 - (tn n : ℝ) / (n : ℝ) := by
        have : (tn n : ℝ) / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr htn_lt_n_R
        linarith
      positivity) (hterm_lb.trans hsingle) (by positivity)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb_tend hupper_tend hlb_le hle_upper

end OeisA357539Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a357539.main :=
  OeisA357539Proof.main_proof
