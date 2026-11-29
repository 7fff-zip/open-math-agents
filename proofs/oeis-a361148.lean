import OMAStatements.S_oeis_a361148
import Mathlib

open Filter Finset Real Topology
open scoped ArithmeticFunction

namespace OeisA361148

private lemma log_one_add_le {x : ℝ} (hx : -1 < x) : log (1 + x) ≤ x :=
  (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)

private lemma div_one_add_le_log {x : ℝ} (hx : 0 ≤ x) : x / (1 + x) ≤ log (1 + x) := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 + x) (by linarith)
  refine h.trans_eq' ?_
  have hne : 1 + x ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu2 : u ≤ 1 / 2) :
    -log (1 - u) ≤ 2 * u := by
  have h := Real.one_sub_inv_le_log_of_pos (x := 1 - u) (by linarith)
  have h1 : -log (1 - u) ≤ (1 - u)⁻¹ - 1 := by linarith
  have hne : 1 - u ≠ 0 := by linarith
  have h2 : (1 - u)⁻¹ - 1 = u / (1 - u) := by
    field_simp [hne]
    ring
  have h3 : u / (1 - u) ≤ 2 * u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact h1.trans (h2 ▸ h3)

private lemma one_sub_pow_le_exp {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    (1 - x) ^ n ≤ exp (-(n : ℝ) * x) := by
  have h1 : 1 - x ≤ exp (-x) := (Real.add_one_le_exp (-x)).trans_eq' (by ring)
  calc
    (1 - x) ^ n ≤ (exp (-x)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
    _ = exp (-(n : ℝ) * x) := by
      rw [← Real.exp_nat_mul]
      ring_nf

private lemma one_sub_one_sub_pow_le {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (1 - x) ^ n ≤ n * x := by
  have h := one_add_mul_le_pow (a := -x) (by linarith) n
  rw [← sub_eq_add_neg, mul_neg] at h
  linarith

private lemma harmonic_le_one_add_log (k : ℕ) : ∑ n ∈ Icc 1 k, (1 : ℝ) / n ≤ 1 + log k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hsplit : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
        ext n
        simp only [mem_insert, mem_Icc]
        omega
      rw [hsplit, sum_insert (by simp)]
      have hstep : (1 : ℝ) / (k + 2 : ℕ) ≤ log (k + 2 : ℕ) - log (k + 1 : ℕ) := by
        have hpos : (0 : ℝ) < (k + 2 : ℕ) / (k + 1 : ℕ) := by positivity
        have hlog := Real.one_sub_inv_le_log_of_pos hpos
        rw [Real.log_div (by positivity) (by positivity)] at hlog
        have halg : 1 - (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / (k + 2 : ℕ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma sum_Icc_sub_mul_eq (A f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Icc a b, (A n - A (n - 1)) * f n =
      A b * f b - A (a - 1) * f a + ∑ n ∈ Ico a b, A n * (f n - f (n + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]
    ring
  | succ b hab ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Ico_succ_top hab, ih]
    rw [show b + 1 - 1 = b by omega]
    ring

private lemma sum_Ico_sub_eq (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ n ∈ Ico a b, (g (n + 1) - g n) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private lemma card_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (d ∣ ·)).card = N / d := by
  rw [← show (Icc 1 (N / d)).card = N / d by simp]
  refine (Finset.card_bij (fun m _ => d * m) ?_ ?_ ?_).symm
  · intro m hm
    rw [mem_Icc] at hm
    simp only [mem_filter, mem_Icc, dvd_mul_right, and_true]
    refine ⟨by nlinarith, (Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le N d)⟩
  · intro m₁ _ m₂ _ h
    exact mul_left_cancel₀ (by omega) h
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    rcases hk.2 with ⟨m, rfl⟩
    refine ⟨m, mem_Icc.mpr ⟨by nlinarith [hk.1.1], ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le (by omega)).2 (by simpa [mul_comm] using hk.1.2)

private lemma log_factorial_eq_sum_log (N : ℕ) :
    log (Nat.factorial N : ℝ) = ∑ k ∈ Icc 1 N, log k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Finset.sum_Icc_succ_top (by omega), ih, add_comm]

private lemma log_factorial_eq_sum_vonMangoldt (N : ℕ) :
    log (Nat.factorial N : ℝ) = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum_log]
  have h1 : ∀ k ∈ Icc 1 N, log k = ∑ d ∈ Icc 1 N, if d ∣ k then Λ d else 0 := by
    intro k hk
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkN : k ≤ N := (mem_Icc.mp hk).2
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hkN⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Icc_dvd N d hd1, mul_comm]

private lemma factorial_le_pow (N : ℕ) : Nat.factorial N ≤ N ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ N) N))

private lemma abs_sum_vonMangoldt_div_sub_log_le (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Icc 1 N, Λ d / d) - log N| ≤ log 4 + 4 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : (N : ℝ) ^ N / (Nat.factorial N : ℝ) ≤ exp N :=
    Real.pow_div_factorial_le_exp (N : ℝ) hNpos.le N
  have hlog_lb : (N : ℝ) * log N - N ≤ log (Nat.factorial N : ℝ) := by
    have h1 : (N : ℝ) ^ N ≤ exp N * (Nat.factorial N : ℝ) := (div_le_iff₀ (by positivity)).mp hpow
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h2
    linarith
  have hlog_ub : log (Nat.factorial N : ℝ) ≤ (N : ℝ) * log N := by
    have h1 : (Nat.factorial N : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast factorial_le_pow N
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hdiff_ge : 0 ≤ (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / d) - log (Nat.factorial N : ℝ) := by
    rw [log_factorial_eq_sum_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun d hd => ?_
    have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hle : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self N d
    have : (N : ℝ) * (Λ d / d) - Λ d * ((N / d : ℕ) : ℝ) = Λ d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
      ring
    rw [this]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hle)
  have hdiff_le : (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / d) - log (Nat.factorial N : ℝ) ≤ (log 4 + 4) * N := by
    rw [log_factorial_eq_sum_vonMangoldt, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hle_sum : ∑ d ∈ Icc 1 N, ((N : ℝ) * (Λ d / d) - Λ d * ((N / d : ℕ) : ℝ)) ≤ ∑ d ∈ Icc 1 N, Λ d := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
      have hlt : (N : ℝ) / d - ((N / d : ℕ) : ℝ) ≤ 1 := by
        have hnat : N < (N / d + 1) * d := by
          have := Nat.div_add_mod N d
          have hmod := Nat.mod_lt N hd1
          nlinarith
        have hreal : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast hnat
        have hdiv : (N : ℝ) / d < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdpos).mpr hreal
        linarith
      calc
        (N : ℝ) * (Λ d / d) - Λ d * ((N / d : ℕ) : ℝ)
            = Λ d * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by ring
        _ ≤ Λ d * 1 := mul_le_mul_of_nonneg_left hlt ArithmeticFunction.vonMangoldt_nonneg
        _ = Λ d := mul_one _
    refine hle_sum.trans ?_
    have hpsi : ∑ d ∈ Icc 1 N, Λ d = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi]
      have hIoc : Ioc 0 ⌊(N : ℝ)⌋₊ = Icc 1 N := by
        ext d
        rw [Nat.floor_natCast, mem_Ioc, mem_Icc]
        omega
      rw [hIoc]
    rw [hpsi]
    exact Chebyshev.psi_le_const_mul_self hNpos.le
  have hlow : -(log 4 + 4) ≤ (∑ d ∈ Icc 1 N, Λ d / d) - log N := by
    have h1 : (N : ℝ) * log N - N ≤ (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / d) := by linarith
    have h2 : log N - 1 ≤ ∑ d ∈ Icc 1 N, Λ d / d := by
      rw [← mul_le_mul_iff_right₀ hNpos]
      linarith
    have hlog4 : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hupp : (∑ d ∈ Icc 1 N, Λ d / d) - log N ≤ log 4 + 4 := by
    have h1 : (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / d) ≤ (N : ℝ) * log N + (log 4 + 4) * N := by linarith
    rw [← mul_le_mul_iff_right₀ hNpos]
    linarith
  exact abs_le.mpr ⟨hlow, hupp⟩

private noncomputable def M_sum (N : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N, log p / p

private noncomputable def A_np (n : ℕ) : ℝ :=
  Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ)

private lemma A_np_eq_sum (n : ℕ) :
    A_np n = ∑ d ∈ (Icc 1 n).filter (¬ ·.Prime), Λ d := by
  unfold A_np
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [mem_filter, mem_Ioc, mem_Icc, Nat.floor_natCast]
  constructor <;> intro h <;> exact ⟨by omega, h.2⟩

private lemma A_np_zero : A_np 0 = 0 := by
  rw [A_np_eq_sum]
  simp

private lemma A_np_sub (n : ℕ) (hn : 1 ≤ n) :
    A_np n - A_np (n - 1) = if ¬ n.Prime then Λ n else 0 := by
  rw [A_np_eq_sum, A_np_eq_sum]
  have hsplit : Icc 1 n = insert n (Icc 1 (n - 1)) := by
    ext d
    simp only [mem_insert, mem_Icc]
    omega
  rw [hsplit, Finset.filter_insert]
  by_cases hp : n.Prime
  · have hnp : ¬ ¬ n.Prime := not_not.mpr hp
    rw [if_neg hnp, if_neg hnp, sub_self]
  · rw [if_pos hp, if_pos hp, Finset.sum_insert]
    · ring
    · simp only [mem_filter, mem_Icc]
      omega

private lemma sum_vonMangoldt_sub_M_sum_le (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Icc 1 N, Λ d / d) - M_sum N| ≤ 8 + 8 * ∑' n : ℕ, (n : ℝ) ^ (-5 / 4 : ℝ) := by
  have hM : M_sum N = ∑ d ∈ Icc 1 N, (if d.Prime then Λ d else 0) / d := by
    unfold M_sum
    rw [Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hd]
    · simp
  have hdiff_eq : (∑ d ∈ Icc 1 N, Λ d / d) - M_sum N =
      ∑ d ∈ Icc 1 N, (A_np d - A_np (d - 1)) * (1 / (d : ℝ)) := by
    rw [hM, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [A_np_sub d (mem_Icc.mp hd).1]
    split_ifs <;> ring
  have hnonneg : 0 ≤ (∑ d ∈ Icc 1 N, Λ d / d) - M_sum N := by
    rw [hdiff_eq]
    refine Finset.sum_nonneg fun d hd => ?_
    rw [A_np_sub d (mem_Icc.mp hd).1]
    by_cases hp : d.Prime
    · rw [if_neg (not_not.mpr hp), zero_mul]
    · rw [if_pos hp]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  rw [abs_of_nonneg hnonneg, hdiff_eq, sum_Icc_sub_mul_eq A_np (fun n => (1 : ℝ) / n) hN,
    A_np_zero, zero_mul, sub_zero]
  have hbound : ∀ n : ℕ, 1 ≤ n → A_np n ≤ 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    intro n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have h1 : A_np n ≤ 2 * √n * log n := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn1)
    have hlog : log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
      Real.log_le_rpow_div hn_pos.le (by norm_num)
    have hlog4 : log (n : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have hsqrt : √(n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    calc
      A_np n ≤ 2 * √(n : ℝ) * log (n : ℝ) := h1
      _ ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (4 * (n : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hsqrt]
        gcongr
      _ = 8 * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        norm_num
  have hterm1 : A_np N * ((1 : ℝ) / N) ≤ 8 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hNpos : (0 : ℝ) < N := by linarith
    calc
      A_np N * ((1 : ℝ) / N) ≤ 8 * (N : ℝ) ^ (3 / 4 : ℝ) * ((1 : ℝ) / N) := by
        gcongr
        exact hbound N hN
      _ = 8 * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (-1 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one]
        ring
      _ = 8 * (N : ℝ) ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_add hNpos]
        norm_num
      _ ≤ 8 * 1 := by
        gcongr
        exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      _ = 8 := mul_one _
  have hsum_tail : ∑ n ∈ Ico 1 N, A_np n * ((1 : ℝ) / n - 1 / ((n + 1 : ℕ) : ℝ)) ≤
      8 * ∑' n : ℕ, (n : ℝ) ^ (-5 / 4 : ℝ) := by
    have hle : ∀ n ∈ Ico 1 N,
        A_np n * ((1 : ℝ) / n - 1 / ((n + 1 : ℕ) : ℝ)) ≤ 8 * (n : ℝ) ^ (-5 / 4 : ℝ) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Ico.mp hn).1
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hdiff_nonneg : 0 ≤ (1 : ℝ) / n - 1 / ((n + 1 : ℕ) : ℝ) := by
        refine sub_nonneg.mpr (one_div_le_one_div_of_le hnpos ?_)
        exact_mod_cast Nat.le_succ n
      have hdiff_le : (1 : ℝ) / n - 1 / ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) := by
        have halg : (1 : ℝ) / n - 1 / ((n + 1 : ℕ) : ℝ) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
          push_cast
          field_simp
          ring
        rw [halg, Real.rpow_neg hnpos.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          one_div]
        gcongr
        nlinarith
      calc
        A_np n * ((1 : ℝ) / n - 1 / ((n + 1 : ℕ) : ℝ))
            ≤ (8 * (n : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ (-2 : ℝ) :=
              mul_le_mul (hbound n hn1) hdiff_le hdiff_nonneg (by positivity)
        _ = 8 * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by ring
        _ = 8 * (n : ℝ) ^ (-5 / 4 : ℝ) := by
          rw [← Real.rpow_add hnpos]
          norm_num
    have hsumm : Summable (fun n : ℕ => (n : ℝ) ^ (-5 / 4 : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    calc
      ∑ n ∈ Ico 1 N, A_np n * ((1 : ℝ) / n - 1 / ((n + 1 : ℕ) : ℝ))
          ≤ ∑ n ∈ Ico 1 N, 8 * (n : ℝ) ^ (-5 / 4 : ℝ) := Finset.sum_le_sum hle
      _ = 8 * ∑ n ∈ Ico 1 N, (n : ℝ) ^ (-5 / 4 : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ 8 * ∑' n : ℕ, (n : ℝ) ^ (-5 / 4 : ℝ) := by
        gcongr
        exact hsumm.sum_le_tsum (Ico 1 N) fun _ _ => by positivity
  linarith

private noncomputable def C₁ : ℝ :=
  (log 4 + 4) + (8 + 8 * ∑' n : ℕ, (n : ℝ) ^ (-5 / 4 : ℝ))

private lemma C₁_nonneg : 0 ≤ C₁ := by
  unfold C₁
  have hlog4 : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  have htsum : 0 ≤ ∑' n : ℕ, (n : ℝ) ^ (-5 / 4 : ℝ) := tsum_nonneg fun _ => by positivity
  linarith

private lemma mertens_first (N : ℕ) (hN : 1 ≤ N) : |M_sum N - log N| ≤ C₁ := by
  have h1 := abs_sum_vonMangoldt_div_sub_log_le N hN
  have h2 := sum_vonMangoldt_sub_M_sum_le N hN
  have htri : |M_sum N - log N| ≤ |((∑ d ∈ Icc 1 N, Λ d / d) - M_sum N)| + |(∑ d ∈ Icc 1 N, Λ d / d) - log N| := by
    have : M_sum N - log N = -((∑ d ∈ Icc 1 N, Λ d / d) - M_sum N) + ((∑ d ∈ Icc 1 N, Λ d / d) - log N) := by
      ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
  unfold C₁
  linarith

private noncomputable def S_sum (N : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p

private noncomputable def R_seq (n : ℕ) : ℝ :=
  M_sum n - log n

private lemma M_sum_one : M_sum 1 = 0 := by
  unfold M_sum
  have : Nat.primesLE 1 = ∅ := by
    rw [Nat.primesLE_eq_filter_Icc_two]
    simp
  rw [this, Finset.sum_empty]

private lemma M_sum_sub (n : ℕ) (hn : 2 ≤ n) :
    M_sum n - M_sum (n - 1) = if n.Prime then log n / n else 0 := by
  unfold M_sum
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, Nat.primesLE_succ]
  split_ifs with hp
  · rw [Finset.sum_insert (Nat.notMem_primesLE m)]
    ring
  · ring

private lemma S_sum_eq_abel (N : ℕ) (hN : 2 ≤ N) :
    S_sum N = M_sum N * (log N)⁻¹ +
      ∑ n ∈ Ico 2 N, M_sum n * ((log n)⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) := by
  have hS : S_sum N = ∑ n ∈ Icc 2 N, (M_sum n - M_sum (n - 1)) * (log n)⁻¹ := by
    unfold S_sum
    rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
    rw [M_sum_sub n hn2]
    split_ifs with hp
    · have hlog : log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hlog]
    · simp
  rw [hS, sum_Icc_sub_mul_eq M_sum (fun n => (log n)⁻¹) hN, show (2 - 1 : ℕ) = 1 from rfl,
    M_sum_one, zero_mul, sub_zero]

private lemma sum_Ico_two_eq_sum_range (f : ℕ → ℝ) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Ico 2 N, f n = ∑ n ∈ range N, if 2 ≤ n then f n else 0 := by
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive (fun n => if 2 ≤ n then f n else 0) (Nat.zero_le 2) hN]
  have h02 : ∑ n ∈ Ico 0 2, (if 2 ≤ n then f n else 0) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [if_neg (by rw [mem_Ico] at hn; omega)]
  have h2N : ∑ n ∈ Ico 2 N, (if 2 ≤ n then f n else 0) = ∑ n ∈ Ico 2 N, f n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [if_pos (mem_Ico.mp hn).1]
  linarith

private lemma mertens_second :
    ∃ M₂ : ℝ, Tendsto (fun N : ℕ => S_sum N - log (log (N : ℝ))) atTop (nhds M₂) := by
  let u₁ : ℕ → ℝ := fun n =>
    if 2 ≤ n then R_seq n * ((log n)⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) else 0
  let v₁ : ℕ → ℝ := fun n =>
    if 2 ≤ n then C₁ * ((log n)⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) else 0
  let u₂ : ℕ → ℝ := fun n =>
    if 2 ≤ n then
      log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) -
        log (n : ℝ) * ((log (n : ℝ))⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹)
    else 0
  have hv₁_nonneg : ∀ n, 0 ≤ v₁ n := by
    intro n
    dsimp only [v₁]
    split_ifs with hn
    · refine mul_nonneg C₁_nonneg (sub_nonneg.mpr ?_)
      have hlog2 : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hle : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) := by
        gcongr
        exact_mod_cast Nat.le_succ n
      exact inv_anti₀ hlog2 hle
    · rfl
  have hv₁_sum : ∀ m, ∑ n ∈ range m, v₁ n ≤ C₁ * (log 2)⁻¹ := by
    intro m
    by_cases hm : 2 ≤ m
    · rw [← sum_Ico_two_eq_sum_range _ m hm]
      have htele : ∑ n ∈ Ico 2 m, C₁ * ((log n)⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) =
          C₁ * ((log 2)⁻¹ - (log m)⁻¹) := by
        rw [← Finset.mul_sum]
        have := sum_Ico_sub_eq (fun k => -(log k)⁻¹) hm
        congr 1
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
      rw [htele]
      have hm_pos : 0 ≤ (log (m : ℝ))⁻¹ :=
        inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m)))
      nlinarith [C₁_nonneg]
    · have hzero : ∑ n ∈ range m, v₁ n = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [mem_range] at hn
        exact if_neg (by omega)
      rw [hzero]
      exact mul_nonneg C₁_nonneg (inv_nonneg.mpr (Real.log_nonneg (by norm_num)))
  have hv₁_summ : Summable v₁ := summable_of_sum_range_le hv₁_nonneg hv₁_sum
  have hu₁_summ : Summable u₁ := by
    refine Summable.of_norm_bounded hv₁_summ fun n => ?_
    dsimp only [u₁, v₁]
    split_ifs with hn
    · rw [Real.norm_eq_abs, abs_mul]
      have hdiff : 0 ≤ (log (n : ℝ))⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹ := by
        refine sub_nonneg.mpr (inv_anti₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < n))) ?_)
        gcongr
        exact_mod_cast Nat.le_succ n
      rw [abs_of_nonneg hdiff]
      exact mul_le_mul_of_nonneg_right (mertens_first n (by omega)) hdiff
    · simp
  have hv₂_summ : Summable (fun n : ℕ => (log 2)⁻¹ ^ 2 * ((1 : ℝ) / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
  have hu₂_summ : Summable u₂ := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hv₂_summ
    · dsimp only [u₂]
      split_ifs with hn
      · have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
        have hlogn : 0 < log (n : ℝ) := Real.log_pos hn_gt1
        have hlogn1 : 0 < log ((n + 1 : ℕ) : ℝ) :=
          hlogn.trans_le (by gcongr; exact_mod_cast Nat.le_succ n)
        let δ : ℝ := (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) / log (n : ℝ)
        have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (by gcongr; exact_mod_cast Nat.le_succ n)) hlogn.le
        have h1δ : 1 + δ = log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) := by
          dsimp only [δ]
          field_simp [hlogn.ne']
          ring
        have hlog_eq : log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) = log (1 + δ) := by
          rw [h1δ, Real.log_div hlogn1.ne' hlogn.ne']
        have hrat_eq : log (n : ℝ) * ((log (n : ℝ))⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) = δ / (1 + δ) := by
          rw [h1δ]
          dsimp only [δ]
          field_simp [hlogn.ne', hlogn1.ne']
        rw [hlog_eq, hrat_eq, sub_nonneg]
        exact div_one_add_le_log hδ0
      · rfl
    · dsimp only [u₂]
      split_ifs with hn
      · have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
        have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
        have hlogn : log 2 ≤ log (n : ℝ) := by
          gcongr
          exact_mod_cast hn
        have hlogn_pos : 0 < log (n : ℝ) := hlog2.trans_le hlogn
        have hlogn1 : 0 < log ((n + 1 : ℕ) : ℝ) :=
          hlogn_pos.trans_le (by gcongr; exact_mod_cast Nat.le_succ n)
        let δ : ℝ := (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) / log (n : ℝ)
        have hδ0 : 0 ≤ δ := div_nonneg (sub_nonneg.mpr (by gcongr; exact_mod_cast Nat.le_succ n)) hlogn_pos.le
        have h1δ : 1 + δ = log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) := by
          dsimp only [δ]
          field_simp [hlogn_pos.ne']
          ring
        have hlog_eq : log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) = log (1 + δ) := by
          rw [h1δ, Real.log_div hlogn1.ne' hlogn_pos.ne']
        have hrat_eq : log (n : ℝ) * ((log (n : ℝ))⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) = δ / (1 + δ) := by
          rw [h1δ]
          dsimp only [δ]
          field_simp [hlogn_pos.ne', hlogn1.ne']
        have hnum : log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ≤ (1 : ℝ) / n := by
          have hnpos : (0 : ℝ) < n := by linarith
          rw [← Real.log_div (by positivity) hnpos.ne',
            show ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + (1 : ℝ) / n from by push_cast; field_simp]
          exact log_one_add_le (by have h0 : (0 : ℝ) ≤ 1 / n := div_nonneg zero_le_one hnpos.le; linarith)
        have hδ_le : δ ≤ (log 2)⁻¹ * ((1 : ℝ) / n) := by
          dsimp only [δ]
          rw [div_eq_mul_inv, mul_comm]
          exact mul_le_mul (inv_anti₀ hlog2 hlogn) hnum (sub_nonneg.mpr (by gcongr; exact_mod_cast Nat.le_succ n))
            (by positivity)
        have hu_le : log (1 + δ) - δ / (1 + δ) ≤ δ ^ 2 := by
          have h1 : log (1 + δ) ≤ δ := log_one_add_le (by linarith)
          have h2 : δ - δ / (1 + δ) = δ ^ 2 / (1 + δ) := by
            field_simp [show (1 + δ ≠ 0) by linarith]
            ring
          have h3 : δ ^ 2 / (1 + δ) ≤ δ ^ 2 := div_le_self (sq_nonneg δ) (by linarith)
          linarith
        rw [hlog_eq, hrat_eq]
        refine hu_le.trans ?_
        calc
          δ ^ 2 ≤ ((log 2)⁻¹ * ((1 : ℝ) / n)) ^ 2 := pow_le_pow_left₀ hδ0 hδ_le 2
          _ = (log 2)⁻¹ ^ 2 * ((1 : ℝ) / (n : ℝ) ^ 2) := by ring
      · positivity
  have hdecomp : ∀ᶠ N : ℕ in atTop,
      S_sum N - log (log (N : ℝ)) =
        (1 - log (log 2)) + R_seq N * (log (N : ℝ))⁻¹ +
          ∑ n ∈ range N, u₁ n - ∑ n ∈ range N, u₂ n := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [S_sum_eq_abel N hN]
    have hlogN : log (N : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < N))).ne'
    have hM : ∀ n, M_sum n = log n + R_seq n := fun n => by
      unfold R_seq
      ring
    have hsplit_sum :
        ∑ n ∈ Ico 2 N, M_sum n * ((log n)⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) =
          ∑ n ∈ Ico 2 N, log n * ((log n)⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) +
            ∑ n ∈ Ico 2 N, R_seq n * ((log n)⁻¹ - (log ((n + 1 : ℕ) : ℝ))⁻¹) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hM n, add_mul]
    have htele_log :
        ∑ n ∈ Ico 2 N, (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))) =
          log (log (N : ℝ)) - log (log 2) := by
      simpa using sum_Ico_sub_eq (fun k => log (log (k : ℝ))) hN
    have hM_top : M_sum N * (log N)⁻¹ = 1 + R_seq N * (log N)⁻¹ := by
      rw [hM N, add_mul, mul_inv_cancel₀ hlogN]
    rw [hsplit_sum, hM_top, ← sum_Ico_two_eq_sum_range _ N hN, ← sum_Ico_two_eq_sum_range _ N hN]
    rw [Finset.sum_sub_distrib, htele_log]
    ring
  have hrem : Tendsto (fun N : ℕ => R_seq N * (log (N : ℝ))⁻¹) atTop (nhds 0) := by
    have hlog_inv : Tendsto (fun N : ℕ => C₁ * (log (N : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop).const_mul C₁
    refine squeeze_zero_norm' ?_ hlog_inv
    filter_upwards [eventually_ge_atTop 2] with N hN
    rw [Real.norm_eq_abs, abs_mul]
    have hinv_pos : 0 ≤ (log (N : ℝ))⁻¹ :=
      inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
    rw [abs_of_nonneg hinv_pos]
    exact mul_le_mul_of_nonneg_right (mertens_first N (by omega)) hinv_pos
  refine ⟨(1 - log (log 2)) + ∑' n, u₁ n - ∑' n, u₂ n, ?_⟩
  refine Tendsto.congr' (hdecomp.mono fun _ h => h.symm) ?_
  simpa using ((((tendsto_const_nhds (x := 1 - log (log 2))).add hrem).add
    hu₁_summ.tendsto_sum_tsum_nat).sub hu₂_summ.tendsto_sum_tsum_nat)

private noncomputable def P_prod (k : ℕ) : ℝ :=
  ∏ p ∈ Nat.primesLE k, (1 - 1 / (p : ℝ))

private lemma P_prod_pos (k : ℕ) : 0 < P_prod k := by
  unfold P_prod
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
  linarith [show (1 : ℝ) / p ≤ 1 / 2 by gcongr]

private lemma mertens_third :
    ∃ M₃ : ℝ, Tendsto (fun k : ℕ => P_prod k * log (k : ℝ)) atTop (nhds M₃) := by
  obtain ⟨M₂, hM₂⟩ := mertens_second
  let tail_nat : ℕ → ℝ := fun n =>
    if n.Prime then log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) else 0
  have htail_summ : Summable tail_nat := by
    refine Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2) fun n => ?_
    dsimp only [tail_nat]
    split_ifs with hn
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.two_le
      have hn_pos : (0 : ℝ) < n := by linarith
      have hx : |(1 : ℝ) / n| < 1 := by
        rw [abs_of_pos (by positivity)]
        exact (div_lt_one hn_pos).mpr (by linarith)
      have hbound := Real.abs_log_sub_add_sum_range_le hx 1
      simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one] at hbound
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / n)] at hbound
      have hadd : (1 : ℝ) / n + log (1 - 1 / (n : ℝ)) = log (1 - 1 / (n : ℝ)) + 1 / (n : ℝ) :=
        add_comm _ _
      rw [Real.norm_eq_abs, ← hadd]
      refine hbound.trans ?_
      have hden : 1 / 2 ≤ 1 - (1 : ℝ) / n := by
        have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr
        linarith
      calc
        ((1 : ℝ) / n) ^ 2 / (1 - 1 / (n : ℝ)) ≤ ((1 : ℝ) / n) ^ 2 / (1 / 2) := by gcongr
        _ = 2 * ((1 : ℝ) / (n : ℝ) ^ 2) := by ring
    · simp
  have htail_tend :
      Tendsto (fun k : ℕ => ∑ p ∈ Nat.primesLE k, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))
        atTop (nhds (∑' n, tail_nat n)) := by
    have hsum_eq : ∀ k : ℕ,
        ∑ p ∈ Nat.primesLE k, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) =
          ∑ n ∈ range (k + 1), tail_nat n := by
      intro k
      rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
    simp_rw [hsum_eq]
    exact htail_summ.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have hexp_eq : ∀ᶠ k : ℕ in atTop,
      P_prod k * log (k : ℝ) =
        exp (-(S_sum k - log (log (k : ℝ))) +
          ∑ p ∈ Nat.primesLE k, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hlogk : 0 < log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have hlog_prod :
        log (P_prod k) = ∑ p ∈ Nat.primesLE k, log (1 - 1 / (p : ℝ)) := by
      unfold P_prod
      refine Real.log_prod fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have : (1 : ℝ) / p ≤ 1 / 2 := by gcongr
      exact ne_of_gt (by linarith)
    have hlog_eq :
        log (P_prod k * log (k : ℝ)) =
          -(S_sum k - log (log (k : ℝ))) +
            ∑ p ∈ Nat.primesLE k, (log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
      rw [Real.log_mul (P_prod_pos k).ne' hlogk.ne', hlog_prod]
      unfold S_sum
      rw [Finset.sum_add_distrib]
      ring
    rw [← hlog_eq, Real.exp_log (mul_pos (P_prod_pos k) hlogk)]
  refine ⟨exp (-M₂ + ∑' n, tail_nat n), ?_⟩
  refine Tendsto.congr' (hexp_eq.mono fun _ h => h.symm) ?_
  exact ((Real.continuous_exp.tendsto (-M₂ + ∑' n, tail_nat n)).comp (hM₂.neg.add htail_tend)).congr
    fun _ => rfl

private lemma tendsto_S_sum_sub_of_log_ratio (a b : ℕ → ℕ)
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hrat : Tendsto (fun k => log (b k : ℝ) / log (a k : ℝ)) atTop (nhds 1)) :
    Tendsto (fun k => S_sum (b k) - S_sum (a k)) atTop (nhds 0) := by
  obtain ⟨M₂, hM₂⟩ := mertens_second
  have ha_evt : ∀ᶠ k in atTop, 2 ≤ a k := ha (eventually_ge_atTop 2)
  have hb_evt : ∀ᶠ k in atTop, 2 ≤ b k := hb (eventually_ge_atTop 2)
  have hdecomp : ∀ᶠ k in atTop,
      S_sum (b k) - S_sum (a k) =
        (S_sum (b k) - log (log (b k : ℝ))) - (S_sum (a k) - log (log (a k : ℝ))) +
          log (log (b k : ℝ) / log (a k : ℝ)) := by
    filter_upwards [ha_evt, hb_evt] with k hak hbk
    have hloga : 0 < log (a k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a k))
    have hlogb : 0 < log (b k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b k))
    rw [Real.log_div hlogb.ne' hloga.ne']
    ring
  refine Tendsto.congr' (hdecomp.mono fun _ h => h.symm) ?_
  have hlog_tend : Tendsto (fun k => log (log (b k : ℝ) / log (a k : ℝ))) atTop (nhds 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hrat
    rw [Real.log_one] at h
    exact h
  simpa using ((hM₂.comp hb).sub (hM₂.comp ha)).add hlog_tend

private noncomputable def term_nat (k n : ℕ) : ℝ :=
  1 - 1 / (n : ℝ) + (1 - 1 / (n : ℝ)) ^ k / (n : ℝ)

private lemma one_sub_le_term_nat {k n : ℕ} (hn : 2 ≤ n) :
    1 - 1 / (n : ℝ) ≤ term_nat k n := by
  unfold term_nat
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnonneg : 0 ≤ 1 - (1 : ℝ) / n := by
    have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr; exact_mod_cast hn
    linarith
  linarith [div_nonneg (pow_nonneg hnonneg k) hn_pos.le]

private lemma term_nat_le_one {k n : ℕ} (hn : 2 ≤ n) : term_nat k n ≤ 1 := by
  unfold term_nat
  have hn_pos : (0 : ℝ) < n := by positivity
  have hnonneg : 0 ≤ 1 - (1 : ℝ) / n := by
    have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr; exact_mod_cast hn
    linarith
  have hle1 : 1 - (1 : ℝ) / n ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / n by positivity]
  have hpow : (1 - (1 : ℝ) / n) ^ k ≤ 1 := pow_le_one₀ hnonneg hle1
  have hdiv : (1 - (1 : ℝ) / n) ^ k / (n : ℝ) ≤ 1 / (n : ℝ) := by gcongr
  linarith

private lemma term_nat_pos {k n : ℕ} (hn : 2 ≤ n) : 0 < term_nat k n := by
  have h1 : 1 / 2 ≤ 1 - (1 : ℝ) / n := by
    have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr; exact_mod_cast hn
    linarith
  linarith [one_sub_le_term_nat (k := k) hn]

private lemma neg_log_term_nat_le {k n : ℕ} (hn : 2 ≤ n) :
    0 ≤ -log (term_nat k n) ∧ -log (term_nat k n) ≤ 2 * (k : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2) := by
  have hpos := term_nat_pos (k := k) hn
  have hle1 := term_nat_le_one (k := k) hn
  let u : ℝ := (1 - (1 - 1 / (n : ℝ)) ^ k) / (n : ℝ)
  have hterm : term_nat k n = 1 - u := by
    unfold term_nat
    dsimp only [u]
    ring
  have hpow_nonneg : 0 ≤ (1 - (1 : ℝ) / n) ^ k := by
    refine pow_nonneg ?_ k
    have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr; exact_mod_cast hn
    linarith
  have hhalf : (1 : ℝ) / n ≤ 1 / 2 := by
    gcongr
    exact_mod_cast hn
  have h1m_nonneg : 0 ≤ 1 - (1 : ℝ) / n := by linarith
  have hu0 : 0 ≤ u := by
    dsimp only [u]
    refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    exact pow_le_one₀ h1m_nonneg (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])
  have hu2 : u ≤ 1 / 2 := by
    dsimp only [u]
    have : 1 - (1 - (1 : ℝ) / n) ^ k ≤ 1 := by linarith
    calc
      (1 - (1 - 1 / (n : ℝ)) ^ k) / (n : ℝ) ≤ 1 / (n : ℝ) := by gcongr
      _ ≤ 1 / 2 := hhalf
  have hneg : 0 ≤ -log (term_nat k n) := neg_nonneg.mpr (Real.log_nonpos hpos.le hle1)
  have hub : -log (term_nat k n) ≤ 2 * u := by
    rw [hterm]
    exact neg_log_one_sub_le_two_mul hu0 hu2
  have hu_le : u ≤ (k : ℝ) / (n : ℝ) ^ 2 := by
    dsimp only [u]
    have h1 : 1 - (1 - (1 : ℝ) / n) ^ k ≤ (k : ℝ) * ((1 : ℝ) / n) :=
      one_sub_one_sub_pow_le (by linarith) k
    calc
      (1 - (1 - 1 / (n : ℝ)) ^ k) / (n : ℝ) ≤ ((k : ℝ) * ((1 : ℝ) / n)) / (n : ℝ) := by gcongr
      _ = (k : ℝ) / (n : ℝ) ^ 2 := by ring
  refine ⟨hneg, ?_⟩
  linarith [show (2 : ℝ) * u ≤ 2 * (k : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2) by
    calc 2 * u ≤ 2 * ((k : ℝ) / (n : ℝ) ^ 2) := by gcongr
      _ = 2 * (k : ℝ) * ((1 : ℝ) / (n : ℝ) ^ 2) := by ring]

private lemma tsum_tail_inv_sq_le (m : ℕ) (hm : 1 ≤ m) :
    ∑' n : ℕ, (1 : ℝ) / ((n + (m + 1) : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) := by
  have hf_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n + (m + 1) : ℕ) : ℝ) ^ 2 := fun _ => by positivity
  refine Real.tsum_le_of_sum_range_le hf_nonneg fun N => ?_
  have htele :
      ∑ n ∈ range N, (1 / ((n + m : ℕ) : ℝ) - 1 / ((n + (m + 1) : ℕ) : ℝ)) =
        1 / (m : ℝ) - 1 / ((N + m : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hle : ∀ n ∈ range N,
      (1 : ℝ) / ((n + (m + 1) : ℕ) : ℝ) ^ 2 ≤
        1 / ((n + m : ℕ) : ℝ) - 1 / ((n + (m + 1) : ℕ) : ℝ) := by
    intro n _
    have hnm_pos : (0 : ℝ) < (n + m : ℕ) := Nat.cast_pos.mpr (by omega)
    have halg :
        1 / ((n + m : ℕ) : ℝ) - 1 / ((n + (m + 1) : ℕ) : ℝ) =
          1 / (((n + m : ℕ) : ℝ) * ((n + (m + 1) : ℕ) : ℝ)) := by
      push_cast
      field_simp
      ring
    rw [halg, sq]
    gcongr
    omega
  calc
    ∑ n ∈ range N, (1 : ℝ) / ((n + (m + 1) : ℕ) : ℝ) ^ 2
        ≤ ∑ n ∈ range N, (1 / ((n + m : ℕ) : ℝ) - 1 / ((n + (m + 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum hle
    _ = 1 / (m : ℝ) - 1 / ((N + m : ℕ) : ℝ) := htele
    _ ≤ 1 / (m : ℝ) := sub_le_self _ (by positivity)

private lemma summable_prime_log_term (k : ℕ) :
    Summable (fun n : ℕ => if n.Prime then log (term_nat k n) else 0) := by
  refine Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (k : ℝ)))
    fun n => ?_
  split_ifs with hn
  · have hb := neg_log_term_nat_le (k := k) hn.two_le
    rw [Real.norm_eq_abs, ← abs_neg, abs_of_nonneg hb.1]
    exact hb.2
  · simp
    positivity

private lemma c_eq_exp_tsum_log (k : ℕ) :
    OMA.S_oeis_a361148.c k = exp (∑' n : ℕ, if n.Prime then log (term_nat k n) else 0) := by
  let f_nat : ℕ → ℝ := fun n => if n.Prime then log (term_nat k n) else 0
  have hf_summ : Summable f_nat := summable_prime_log_term k
  have hp_summ : Summable (fun p : Nat.Primes => f_nat (p : ℕ)) :=
    hf_summ.comp_injective Subtype.coe_injective
  have hhasSum : HasSum (fun p : Nat.Primes => log (term_nat k (p : ℕ)))
      (∑' p : Nat.Primes, log (term_nat k (p : ℕ))) := by
    have hp_summ' : Summable (fun p : Nat.Primes => log (term_nat k (p : ℕ))) := by
      refine hp_summ.congr fun p => ?_
      simp [f_nat, p.prop]
    exact hp_summ'.hasSum
  have hhasProd : HasProd (fun p : Nat.Primes => term_nat k (p : ℕ))
      (exp (∑' p : Nat.Primes, log (term_nat k (p : ℕ)))) := by
    change Tendsto (fun s : Finset Nat.Primes => ∏ p ∈ s, term_nat k (p : ℕ)) atTop _
    have hprod_eq : (fun s : Finset Nat.Primes => ∏ p ∈ s, term_nat k (p : ℕ)) =
        (fun s : Finset Nat.Primes => exp (∑ p ∈ s, log (term_nat k (p : ℕ)))) := by
      ext s
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun p _ => ?_
      exact (Real.exp_log (term_nat_pos (k := k) p.prop.two_le)).symm
    rw [hprod_eq]
    exact ((Real.continuous_exp.tendsto _).comp hhasSum).congr fun _ => rfl
  have hc_eq : OMA.S_oeis_a361148.c k = exp (∑' p : Nat.Primes, log (term_nat k (p : ℕ))) := by
    unfold OMA.S_oeis_a361148.c
    exact hhasProd.tprod_eq
  rw [hc_eq]
  congr 1
  have hinj : Function.Injective (Subtype.val : Nat.Primes → ℕ) := Subtype.coe_injective
  have hzero : ∀ n ∉ Set.range (Subtype.val : Nat.Primes → ℕ), f_nat n = 0 := by
    intro n hn
    simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right] at hn
    dsimp only [f_nat]
    exact if_neg hn
  have hhs := (hinj.hasSum_iff hzero).mpr hf_summ.hasSum
  calc
    ∑' p : Nat.Primes, log (term_nat k (p : ℕ)) = ∑' p : Nat.Primes, f_nat (p : ℕ) := by
      refine tsum_congr fun p => ?_
      simp [f_nat, p.prop]
    _ = ∑' n : ℕ, f_nat n := hhs.tsum_eq

private lemma sum_primes_Ico (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Ico (a + 1) (b + 1), (if n.Prime then (1 : ℝ) / n else 0) = S_sum b - S_sum a := by
  unfold S_sum
  have ha : ∑ p ∈ Nat.primesLE a, (1 : ℝ) / p =
      ∑ n ∈ range (a + 1), (if n.Prime then (1 : ℝ) / n else 0) := by
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
  have hb : ∑ p ∈ Nat.primesLE b, (1 : ℝ) / p =
      ∑ n ∈ range (b + 1), (if n.Prime then (1 : ℝ) / n else 0) := by
    rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
  rw [ha, hb, Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive (fun n => if n.Prime then (1 : ℝ) / n else 0)
      (Nat.zero_le (a + 1)) (Nat.add_le_add_right hab 1)]
  ring

private noncomputable def m₁ (k : ℕ) : ℕ := ⌊(k : ℝ) / log (k : ℝ)⌋₊

private noncomputable def m₂ (k : ℕ) : ℕ := ⌊(k : ℝ) * log (k : ℝ)⌋₊

private noncomputable def diff_nat (k n : ℕ) : ℝ :=
  if n.Prime then log (term_nat k n) - (if n ≤ k then log (1 - 1 / (n : ℝ)) else 0) else 0

private lemma summable_diff_nat (k : ℕ) : Summable (diff_nat k) := by
  let f_nat : ℕ → ℝ := fun n => if n.Prime then log (term_nat k n) else 0
  let h_nat : ℕ → ℝ := fun n => if n.Prime ∧ n ≤ k then log (1 - 1 / (n : ℝ)) else 0
  have hh_summ : Summable h_nat := by
    refine summable_of_ne_finset_zero (s := range (k + 1)) fun n hn => ?_
    rw [mem_range] at hn
    dsimp only [h_nat]
    rw [if_neg (by omega)]
  have hsub : diff_nat k = fun n => f_nat n - h_nat n := by
    ext n
    dsimp only [diff_nat, f_nat, h_nat]
    split_ifs with hp hnk <;> simp_all
  rw [hsub]
  exact (summable_prime_log_term k).sub hh_summ

private lemma tendsto_div_log_atTop : Tendsto (fun k : ℕ => (k : ℝ) / log (k : ℝ)) atTop atTop := by
  have hlog_div_id : Tendsto (fun k : ℕ => log (k : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ k : ℕ in atTop, 0 < log (k : ℝ) / (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < k))) (by positivity)
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div_id hpos)
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k _
  simp [inv_div]

private lemma tendsto_m1_rat : Tendsto (fun k : ℕ => log (k : ℝ) / log (m₁ k : ℝ)) atTop (nhds 1) := by
  have hlog_nat_tend : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge2 : ∀ᶠ k : ℕ in atTop, 2 ≤ log (k : ℝ) := hlog_nat_tend (eventually_ge_atTop 2)
  have hloglog_div : Tendsto (fun k : ℕ => log (log (k : ℝ)) / log (k : ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_nat_tend
  have hm₁_tend : Tendsto m₁ atTop atTop := tendsto_nat_floor_atTop.comp tendsto_div_log_atTop
  have hm₁_inv : Tendsto (fun k : ℕ => log (m₁ k : ℝ) / log (k : ℝ)) atTop (nhds 1) := by
    have hlb : ∀ᶠ k : ℕ in atTop,
        1 - (log 2 + log (log (k : ℝ))) / log (k : ℝ) ≤ log (m₁ k : ℝ) / log (k : ℝ) := by
      filter_upwards [hlog_ge2, tendsto_div_log_atTop (eventually_ge_atTop 2)] with k hlk hdiv2
      change 2 ≤ (k : ℝ) / log (k : ℝ) at hdiv2
      have hlk_pos : 0 < log (k : ℝ) := by linarith
      have hk_pos : (0 : ℝ) < k := by
        have : (0 : ℝ) < (k : ℝ) / log (k : ℝ) := by linarith
        exact (div_pos_iff_of_pos_right hlk_pos).mp this
      have hfloor : (k : ℝ) / (2 * log (k : ℝ)) ≤ (m₁ k : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((k : ℝ) / log (k : ℝ))
        change (k : ℝ) / log (k : ℝ) < (m₁ k : ℝ) + 1 at hlt
        have h1 : (k : ℝ) / (2 * log (k : ℝ)) = ((k : ℝ) / log (k : ℝ)) / 2 := by ring
        linarith
      have hden_pos : 0 < 2 * log (k : ℝ) := by linarith
      have harg_pos : 0 < (k : ℝ) / (2 * log (k : ℝ)) := div_pos hk_pos hden_pos
      have hlogm : log ((k : ℝ) / (2 * log (k : ℝ))) ≤ log (m₁ k : ℝ) :=
        Real.log_le_log harg_pos hfloor
      rw [Real.log_div hk_pos.ne' hden_pos.ne', Real.log_mul two_ne_zero hlk_pos.ne'] at hlogm
      rw [le_div_iff₀ hlk_pos]
      have halg : (1 - (log 2 + log (log (k : ℝ))) / log (k : ℝ)) * log (k : ℝ) =
          log (k : ℝ) - (log 2 + log (log (k : ℝ))) := by
        field_simp [hlk_pos.ne']
      linarith
    have hub : ∀ᶠ k : ℕ in atTop, log (m₁ k : ℝ) / log (k : ℝ) ≤ 1 := by
      filter_upwards [hlog_ge2, hm₁_tend (eventually_ge_atTop 2)] with k hlk hm1
      change 2 ≤ m₁ k at hm1
      have hlk_pos : 0 < log (k : ℝ) := by linarith
      have hm1_le : (m₁ k : ℝ) ≤ (k : ℝ) := by
        have h1 : (m₁ k : ℝ) ≤ (k : ℝ) / log (k : ℝ) :=
          Nat.floor_le (div_nonneg (Nat.cast_nonneg k) hlk_pos.le)
        have h2 : (k : ℝ) / log (k : ℝ) ≤ (k : ℝ) := div_le_self (Nat.cast_nonneg k) (by linarith)
        exact h1.trans h2
      rw [div_le_one hlk_pos]
      exact Real.log_le_log (by exact_mod_cast (by omega : 0 < m₁ k)) hm1_le
    have hlow_tend : Tendsto (fun k : ℕ => 1 - (log 2 + log (log (k : ℝ))) / log (k : ℝ))
        atTop (nhds 1) := by
      have hlog2 : Tendsto (fun k : ℕ => log 2 / log (k : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlog_nat_tend
      simpa [add_div] using tendsto_const_nhds.sub (hlog2.add hloglog_div)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend tendsto_const_nhds hlb hub
  simpa using hm₁_inv.inv₀ one_ne_zero

private lemma tendsto_m2_rat : Tendsto (fun k : ℕ => log (m₂ k : ℝ) / log (k : ℝ)) atTop (nhds 1) := by
  have hlog_nat_tend : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge2 : ∀ᶠ k : ℕ in atTop, 2 ≤ log (k : ℝ) := hlog_nat_tend (eventually_ge_atTop 2)
  have hloglog_div : Tendsto (fun k : ℕ => log (log (k : ℝ)) / log (k : ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog_nat_tend
  have hlb : ∀ᶠ k : ℕ in atTop, 1 ≤ log (m₂ k : ℝ) / log (k : ℝ) := by
    filter_upwards [hlog_ge2, eventually_ge_atTop 4] with k hlk hk4
    have hlk_pos : 0 < log (k : ℝ) := by linarith
    have hk_le : k ≤ m₂ k :=
      Nat.le_floor (by nlinarith [show (4 : ℝ) ≤ k by exact_mod_cast hk4])
    rw [one_le_div hlk_pos]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hk_le)
  have hub : ∀ᶠ k : ℕ in atTop,
      log (m₂ k : ℝ) / log (k : ℝ) ≤ 1 + log (log (k : ℝ)) / log (k : ℝ) := by
    filter_upwards [hlog_ge2, eventually_ge_atTop 4] with k hlk hk4
    have hlk_pos : 0 < log (k : ℝ) := by linarith
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hm2_pos : 0 < m₂ k := by
      have : 1 ≤ m₂ k := Nat.le_floor (by push_cast; nlinarith [show (4 : ℝ) ≤ k by exact_mod_cast hk4])
      omega
    have hm2_le : (m₂ k : ℝ) ≤ (k : ℝ) * log (k : ℝ) := Nat.floor_le (by positivity)
    have hlogm := Real.log_le_log (by exact_mod_cast hm2_pos) hm2_le
    rw [Real.log_mul hk_pos.ne' hlk_pos.ne'] at hlogm
    rw [div_le_iff₀ hlk_pos]
    have halg : (1 + log (log (k : ℝ)) / log (k : ℝ)) * log (k : ℝ) =
        log (k : ℝ) + log (log (k : ℝ)) := by
      field_simp [hlk_pos.ne']
    linarith
  have hub_tend : Tendsto (fun k : ℕ => 1 + log (log (k : ℝ)) / log (k : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hloglog_div
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_tend hlb hub

private lemma diff_nat_le_of_prime {k n : ℕ} (hk : 1 ≤ k) (hn : n.Prime) (hnk : n ≤ k) :
    0 ≤ diff_nat k n ∧ diff_nat k n ≤ (1 - 1 / (n : ℝ)) ^ (k - 1) / (n : ℝ) := by
  have hn2 : 2 ≤ n := hn.two_le
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1m_pos : 0 < 1 - (1 : ℝ) / n := by
    have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr; exact_mod_cast hn2
    linarith
  have hterm_eq : term_nat k n / (1 - 1 / (n : ℝ)) = 1 + (1 - 1 / (n : ℝ)) ^ (k - 1) / (n : ℝ) := by
    rw [div_eq_iff h1m_pos.ne']
    have hk_succ : k = (k - 1) + 1 := by omega
    unfold term_nat
    conv_lhs => rw [hk_succ, pow_succ]
    ring
  have heq : diff_nat k n = log (1 + (1 - 1 / (n : ℝ)) ^ (k - 1) / (n : ℝ)) := by
    unfold diff_nat
    rw [if_pos hn, if_pos hnk, ← Real.log_div (term_nat_pos (k := k) hn2).ne' h1m_pos.ne', hterm_eq]
  rw [heq]
  have hpow_nonneg : 0 ≤ (1 - (1 : ℝ) / n) ^ (k - 1) / (n : ℝ) :=
    div_nonneg (pow_nonneg h1m_pos.le _) hn_pos.le
  exact ⟨Real.log_nonneg (by linarith), log_one_add_le (by linarith)⟩

private lemma piece1_norm_le {k : ℕ} (hk4 : 4 ≤ k) (hlk : 2 ≤ log (k : ℝ)) (hm1_le : m₁ k ≤ k) :
    ‖∑ n ∈ Ico 2 (m₁ k + 1), diff_nat k n‖ ≤ exp (1 / 2) * (1 + log (k : ℝ)) / (k : ℝ) := by
  have hnonneg : 0 ≤ ∑ n ∈ Ico 2 (m₁ k + 1), diff_nat k n := by
    refine Finset.sum_nonneg fun n hn => ?_
    by_cases hp : n.Prime
    · exact (diff_nat_le_of_prime (k := k) (by omega) hp (by rw [mem_Ico] at hn; omega)).1
    · simp [diff_nat, hp]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
  have hterm_le : ∀ n ∈ Ico 2 (m₁ k + 1),
      diff_nat k n ≤ (exp (1 / 2) / (k : ℝ)) * ((1 : ℝ) / n) := by
    intro n hn
    rw [mem_Ico] at hn
    by_cases hp : n.Prime
    · have h1 := (diff_nat_le_of_prime (k := k) (by omega) hp (by omega)).2
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
      have hn_pos : (0 : ℝ) < n := by linarith
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hnm1 : (n : ℝ) ≤ (k : ℝ) / log (k : ℝ) := by
        have : (n : ℝ) ≤ (m₁ k : ℝ) := by exact_mod_cast (by omega : n ≤ m₁ k)
        exact this.trans (Nat.floor_le (div_nonneg hk_pos.le (by linarith)))
      have hdiv_ge : log (k : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have := (le_div_iff₀ (show 0 < log (k : ℝ) by linarith)).mp hnm1
        linarith
      have hexp_arg : -((k - 1 : ℕ) : ℝ) * (1 / (n : ℝ)) ≤ 1 / 2 - log (k : ℝ) := by
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hk_cast]
        have hhalf : (1 : ℝ) / n ≤ 1 / 2 := by gcongr
        nlinarith [show (-((k : ℝ) - 1)) * (1 / (n : ℝ)) = -((k : ℝ) / (n : ℝ)) + 1 / (n : ℝ) by ring]
      have hpow_le : (1 - (1 : ℝ) / n) ^ (k - 1) ≤ exp (1 / 2) / (k : ℝ) := by
        have hinv_le1 : (1 : ℝ) / n ≤ 1 := by
          have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr
          linarith
        refine (one_sub_pow_le_exp hinv_le1 (k - 1)).trans ?_
        refine (Real.exp_le_exp.mpr hexp_arg).trans_eq ?_
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log hk_pos, ← div_eq_mul_inv]
      calc
        diff_nat k n ≤ (1 - 1 / (n : ℝ)) ^ (k - 1) / (n : ℝ) := h1
        _ = (1 - 1 / (n : ℝ)) ^ (k - 1) * ((1 : ℝ) / n) := by ring
        _ ≤ (exp (1 / 2) / (k : ℝ)) * ((1 : ℝ) / n) := by gcongr
    · simp [diff_nat, hp]
      positivity
  have hsub_sum : ∑ n ∈ Ico 2 (m₁ k + 1), (1 : ℝ) / n ≤ ∑ n ∈ Icc 1 k, (1 : ℝ) / n := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
    intro n hn
    rw [mem_Ico] at hn
    rw [mem_Icc]
    omega
  calc
    ∑ n ∈ Ico 2 (m₁ k + 1), diff_nat k n
        ≤ ∑ n ∈ Ico 2 (m₁ k + 1), (exp (1 / 2) / (k : ℝ)) * ((1 : ℝ) / n) :=
          Finset.sum_le_sum hterm_le
    _ = (exp (1 / 2) / (k : ℝ)) * ∑ n ∈ Ico 2 (m₁ k + 1), (1 : ℝ) / n := by
          rw [← Finset.mul_sum]
    _ ≤ (exp (1 / 2) / (k : ℝ)) * ∑ n ∈ Icc 1 k, (1 : ℝ) / n :=
          mul_le_mul_of_nonneg_left hsub_sum (by positivity)
    _ ≤ (exp (1 / 2) / (k : ℝ)) * (1 + log (k : ℝ)) := by
          gcongr
          exact harmonic_le_one_add_log k
    _ = exp (1 / 2) * (1 + log (k : ℝ)) / (k : ℝ) := by ring

private lemma piece2_norm_le {k : ℕ} (hk4 : 4 ≤ k) (hm1_le : m₁ k ≤ k) :
    ‖∑ n ∈ Ico (m₁ k + 1) (k + 1), diff_nat k n‖ ≤ S_sum k - S_sum (m₁ k) := by
  have hnonneg : 0 ≤ ∑ n ∈ Ico (m₁ k + 1) (k + 1), diff_nat k n := by
    refine Finset.sum_nonneg fun n hn => ?_
    by_cases hp : n.Prime
    · exact (diff_nat_le_of_prime (by omega) hp (by rw [mem_Ico] at hn; omega)).1
    · simp [diff_nat, hp]
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, ← sum_primes_Ico (m₁ k) k hm1_le]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [mem_Ico] at hn
  by_cases hp : n.Prime
  · rw [if_pos hp]
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have h1m_pos : 0 ≤ 1 - (1 : ℝ) / n := by
      have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr
      linarith
    have h1m_le : 1 - (1 : ℝ) / n ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    have hpow_le : (1 - (1 : ℝ) / n) ^ (k - 1) ≤ 1 := pow_le_one₀ h1m_pos h1m_le
    exact (diff_nat_le_of_prime (by omega) hp (by omega)).2.trans
      (div_le_div_of_nonneg_right hpow_le (by positivity))
  · simp [diff_nat, hp]

private lemma piece3_norm_le {k : ℕ} (hk_le_m2 : k ≤ m₂ k) :
    ‖∑ n ∈ Ico (k + 1) (m₂ k + 1), diff_nat k n‖ ≤ 2 * (S_sum (m₂ k) - S_sum k) := by
  have hnonpos : ∑ n ∈ Ico (k + 1) (m₂ k + 1), diff_nat k n ≤ 0 := by
    refine Finset.sum_nonpos fun n hn => ?_
    rw [mem_Ico] at hn
    unfold diff_nat
    split_ifs with hp hnk
    · omega
    · rw [sub_zero]
      exact Real.log_nonpos (term_nat_pos (k := k) hp.two_le).le (term_nat_le_one (k := k) hp.two_le)
    · rfl
  rw [Real.norm_eq_abs, abs_of_nonpos hnonpos, ← Finset.sum_neg_distrib,
    ← sum_primes_Ico k (m₂ k) hk_le_m2, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [mem_Ico] at hn
  by_cases hp : n.Prime
  · rw [if_pos hp]
    unfold diff_nat
    rw [if_pos hp, if_neg (by omega), sub_zero]
    have hn2 : 2 ≤ n := hp.two_le
    let u : ℝ := (1 - (1 - 1 / (n : ℝ)) ^ k) / (n : ℝ)
    have hterm : term_nat k n = 1 - u := by
      unfold term_nat
      dsimp only [u]
      ring
    have h1m_nonneg : 0 ≤ 1 - (1 : ℝ) / n := by
      have : (1 : ℝ) / n ≤ 1 / 2 := by gcongr; exact_mod_cast hn2
      linarith
    have h1m_le : 1 - (1 : ℝ) / n ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
    have hpow_le : (1 - (1 : ℝ) / n) ^ k ≤ 1 := pow_le_one₀ h1m_nonneg h1m_le
    have hpow_nonneg : 0 ≤ (1 - (1 : ℝ) / n) ^ k := pow_nonneg h1m_nonneg k
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hpow_le) (by positivity)
    have hu_le : u ≤ 1 / (n : ℝ) := by
      dsimp only [u]
      gcongr
      linarith
    have hu2 : u ≤ 1 / 2 := hu_le.trans (by gcongr; exact_mod_cast hn2)
    rw [hterm]
    exact (neg_log_one_sub_le_two_mul hu0 hu2).trans (by linarith)
  · simp [diff_nat, hp]

private lemma piece4_norm_le {k : ℕ} (hk4 : 4 ≤ k) (hlk : 2 ≤ log (k : ℝ)) (hk_le_m2 : k ≤ m₂ k) :
    ‖∑' n : ℕ, diff_nat k (n + (m₂ k + 1))‖ ≤ 2 / (log (k : ℝ) - 1) := by
  have hshift_summ : Summable (fun n : ℕ => diff_nat k (n + (m₂ k + 1))) :=
    (summable_nat_add_iff (m₂ k + 1)).mpr (summable_diff_nat k)
  have hm2_pos : 1 ≤ m₂ k := by omega
  have hterm_bound : ∀ n : ℕ, ‖diff_nat k (n + (m₂ k + 1))‖ ≤
      2 * (k : ℝ) * ((1 : ℝ) / ((n + (m₂ k + 1) : ℕ) : ℝ) ^ 2) := by
    intro n
    unfold diff_nat
    split_ifs with hp hnk
    · omega
    · rw [sub_zero]
      have hb := neg_log_term_nat_le (k := k) hp.two_le
      rw [Real.norm_eq_abs, ← abs_neg, abs_of_nonneg hb.1]
      exact hb.2
    · simp; positivity
  have hmaj_summ : Summable (fun n : ℕ => 2 * (k : ℝ) * ((1 : ℝ) / ((n + (m₂ k + 1) : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff (m₂ k + 1)).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left _
  have hnorm_le : ‖∑' n : ℕ, diff_nat k (n + (m₂ k + 1))‖ ≤
      ∑' n : ℕ, 2 * (k : ℝ) * ((1 : ℝ) / ((n + (m₂ k + 1) : ℕ) : ℝ) ^ 2) :=
    (norm_tsum_le_tsum_norm hshift_summ.norm).trans
      (hshift_summ.norm.tsum_le_tsum hterm_bound hmaj_summ)
  have hm2_lb : (k : ℝ) * (log (k : ℝ) - 1) ≤ (m₂ k : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((k : ℝ) * log (k : ℝ))
    change (k : ℝ) * log (k : ℝ) < (m₂ k : ℝ) + 1 at hlt
    nlinarith [show (4 : ℝ) ≤ k by exact_mod_cast hk4]
  have hden_pos : 0 < (k : ℝ) * (log (k : ℝ) - 1) := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    nlinarith
  calc
    ‖∑' n : ℕ, diff_nat k (n + (m₂ k + 1))‖
        ≤ ∑' n : ℕ, 2 * (k : ℝ) * ((1 : ℝ) / ((n + (m₂ k + 1) : ℕ) : ℝ) ^ 2) := hnorm_le
    _ = (2 * (k : ℝ)) * ∑' n : ℕ, (1 : ℝ) / ((n + (m₂ k + 1) : ℕ) : ℝ) ^ 2 := tsum_mul_left
    _ ≤ (2 * (k : ℝ)) * (1 / (m₂ k : ℝ)) := by
          gcongr
          exact tsum_tail_inv_sq_le (m₂ k) hm2_pos
    _ ≤ (2 * (k : ℝ)) * (1 / ((k : ℝ) * (log (k : ℝ) - 1))) := by gcongr
    _ = 2 / (log (k : ℝ) - 1) := by
          have hk_pos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          field_simp [hk_pos]

private lemma c_div_P_prod_eq_exp (k : ℕ) :
    OMA.S_oeis_a361148.c k / P_prod k = exp (∑' n : ℕ, diff_nat k n) := by
  let f_nat : ℕ → ℝ := fun n => if n.Prime then log (term_nat k n) else 0
  let h_nat : ℕ → ℝ := fun n => if n.Prime ∧ n ≤ k then log (1 - 1 / (n : ℝ)) else 0
  have hh_summ : Summable h_nat := by
    refine summable_of_ne_finset_zero (s := range (k + 1)) fun n hn => ?_
    rw [mem_range] at hn
    dsimp only [h_nat]
    rw [if_neg (by omega)]
  have hlogP : log (P_prod k) = ∑' n : ℕ, h_nat n := by
    have h1 : log (P_prod k) = ∑ p ∈ Nat.primesLE k, log (1 - 1 / (p : ℝ)) := by
      unfold P_prod
      refine Real.log_prod fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
      have : (1 : ℝ) / p ≤ 1 / 2 := by gcongr
      exact ne_of_gt (by linarith)
    have h2 : ∑ p ∈ Nat.primesLE k, log (1 - 1 / (p : ℝ)) = ∑ n ∈ range (k + 1), h_nat n := by
      rw [Nat.primesLE_eq_filter_range, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hnk : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
      dsimp only [h_nat]
      by_cases hp : n.Prime
      · rw [if_pos hp, if_pos ⟨hp, hnk⟩]
      · rw [if_neg hp, if_neg (fun h => hp h.1)]
    have h3 : ∑ n ∈ range (k + 1), h_nat n = ∑' n : ℕ, h_nat n := by
      refine (tsum_eq_sum fun n hn => ?_).symm
      have hnk : ¬ n ≤ k := by rw [mem_range] at hn; omega
      dsimp only [h_nat]
      exact if_neg (fun h => hnk h.2)
    rw [h1, h2, h3]
  have hsub : diff_nat k = fun n => f_nat n - h_nat n := by
    ext n
    dsimp only [diff_nat, f_nat, h_nat]
    split_ifs with hp hnk <;> simp_all
  rw [c_eq_exp_tsum_log k, show P_prod k = exp (log (P_prod k)) from (Real.exp_log (P_prod_pos k)).symm,
    ← Real.exp_sub, hlogP, hsub, (summable_prime_log_term k).tsum_sub hh_summ]

private lemma tendsto_c_div_P_prod :
    Tendsto (fun k : ℕ => OMA.S_oeis_a361148.c k / P_prod k) atTop (nhds 1) := by
  have hlog_nat_tend : Tendsto (fun k : ℕ => log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge2 : ∀ᶠ k : ℕ in atTop, 2 ≤ log (k : ℝ) := hlog_nat_tend (eventually_ge_atTop 2)
  have hlog_div_id : Tendsto (fun k : ℕ => log (k : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hm₁_tend : Tendsto m₁ atTop atTop := tendsto_nat_floor_atTop.comp tendsto_div_log_atTop
  have hm₂_tend : Tendsto m₂ atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_nat_tend)
  have hS₁ : Tendsto (fun k => S_sum k - S_sum (m₁ k)) atTop (nhds 0) :=
    tendsto_S_sum_sub_of_log_ratio m₁ id hm₁_tend tendsto_id tendsto_m1_rat
  have hS₂ : Tendsto (fun k => S_sum (m₂ k) - S_sum k) atTop (nhds 0) :=
    tendsto_S_sum_sub_of_log_ratio id m₂ tendsto_id hm₂_tend tendsto_m2_rat
  have hpiece1_tend : Tendsto (fun k : ℕ => exp (1 / 2) * (1 + log (k : ℝ)) / (k : ℝ)) atTop (nhds 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / (k : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => exp (1 / 2) * ((1 : ℝ) / (k : ℝ) + log (k : ℝ) / (k : ℝ)))
        atTop (nhds 0) := by
      simpa using (h1.add hlog_div_id).const_mul (exp (1 / 2))
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    field_simp [hk_pos]
  have hpiece4_tend : Tendsto (fun k : ℕ => 2 / (log (k : ℝ) - 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (hlog_nat_tend.atTop_add tendsto_const_nhds)
  have hbound_tend :
      Tendsto (fun k : ℕ =>
          exp (1 / 2) * (1 + log (k : ℝ)) / (k : ℝ) +
          (S_sum k - S_sum (m₁ k)) +
          2 * (S_sum (m₂ k) - S_sum k) +
          2 / (log (k : ℝ) - 1)) atTop (nhds 0) := by
    simpa using ((hpiece1_tend.add hS₁).add (hS₂.const_mul 2)).add hpiece4_tend
  have hdiff_tend : Tendsto (fun k : ℕ => ∑' n : ℕ, diff_nat k n) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ hbound_tend
    filter_upwards [hlog_ge2, eventually_ge_atTop 4, hm₁_tend (eventually_ge_atTop 1)] with k hlk hk4 hm1_pos
    change 1 ≤ m₁ k at hm1_pos
    have hm1_le : m₁ k ≤ k := by
      have h1 : (m₁ k : ℝ) ≤ (k : ℝ) / log (k : ℝ) :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg k) (by linarith))
      have h2 : (k : ℝ) / log (k : ℝ) ≤ (k : ℝ) := div_le_self (Nat.cast_nonneg k) (by linarith)
      exact_mod_cast h1.trans h2
    have hk_le_m2 : k ≤ m₂ k :=
      Nat.le_floor (by nlinarith [show (4 : ℝ) ≤ k by exact_mod_cast hk4])
    have hsplit :
        ∑' n : ℕ, diff_nat k n =
          ∑ n ∈ Ico 2 (m₁ k + 1), diff_nat k n +
          ∑ n ∈ Ico (m₁ k + 1) (k + 1), diff_nat k n +
          ∑ n ∈ Ico (k + 1) (m₂ k + 1), diff_nat k n +
          ∑' n : ℕ, diff_nat k (n + (m₂ k + 1)) := by
      have hs := ((summable_diff_nat k).sum_add_tsum_nat_add (m₂ k + 1)).symm
      have hrange1 :
          ∑ n ∈ range (m₂ k + 1), diff_nat k n =
            ∑ n ∈ Ico 0 (k + 1), diff_nat k n +
            ∑ n ∈ Ico (k + 1) (m₂ k + 1), diff_nat k n := by
        rw [Finset.range_eq_Ico]
        exact (Finset.sum_Ico_consecutive (diff_nat k) (Nat.zero_le (k + 1))
          (Nat.add_le_add_right hk_le_m2 1)).symm
      have hrange2 :
          ∑ n ∈ Ico 0 (k + 1), diff_nat k n =
            ∑ n ∈ Ico 0 (m₁ k + 1), diff_nat k n +
            ∑ n ∈ Ico (m₁ k + 1) (k + 1), diff_nat k n :=
        (Finset.sum_Ico_consecutive (diff_nat k) (Nat.zero_le (m₁ k + 1))
          (Nat.add_le_add_right hm1_le 1)).symm
      have h02 : ∑ n ∈ Ico 0 (m₁ k + 1), diff_nat k n = ∑ n ∈ Ico 2 (m₁ k + 1), diff_nat k n := by
        have hcons := Finset.sum_Ico_consecutive (diff_nat k) (Nat.zero_le 2) (by omega : 2 ≤ m₁ k + 1)
        have hz : ∑ n ∈ Ico 0 2, diff_nat k n = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          rw [mem_Ico] at hn
          have hnp : ¬ n.Prime := by
            rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl <;> decide
          simp [diff_nat, hnp]
        linarith
      linarith
    have hp1 := piece1_norm_le hk4 hlk hm1_le
    have hp2 := piece2_norm_le hk4 hm1_le
    have hp3 := piece3_norm_le hk_le_m2
    have hp4 := piece4_norm_le hk4 hlk hk_le_m2
    rw [hsplit]
    have htri :
        ‖∑ n ∈ Ico 2 (m₁ k + 1), diff_nat k n +
          ∑ n ∈ Ico (m₁ k + 1) (k + 1), diff_nat k n +
          ∑ n ∈ Ico (k + 1) (m₂ k + 1), diff_nat k n +
          ∑' n : ℕ, diff_nat k (n + (m₂ k + 1))‖ ≤
          ‖∑ n ∈ Ico 2 (m₁ k + 1), diff_nat k n‖ +
          ‖∑ n ∈ Ico (m₁ k + 1) (k + 1), diff_nat k n‖ +
          ‖∑ n ∈ Ico (k + 1) (m₂ k + 1), diff_nat k n‖ +
          ‖∑' n : ℕ, diff_nat k (n + (m₂ k + 1))‖ :=
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl)
    linarith
  simpa [Real.exp_zero] using
    (((Real.continuous_exp.tendsto 0).comp hdiff_tend).congr fun k => (c_div_P_prod_eq_exp k).symm)

end OeisA361148

theorem OMA.solution : type_of% @OMA.S_oeis_a361148.main := by
  obtain ⟨M₃, hM₃⟩ := OeisA361148.mertens_third
  refine ⟨1 * M₃, ?_⟩
  have hmul := OeisA361148.tendsto_c_div_P_prod.mul hM₃
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k _
  have hP := (OeisA361148.P_prod_pos k).ne'
  field_simp [hP]
