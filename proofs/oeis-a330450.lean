import OMAStatements.S_oeis_a330450

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped BigOperators Topology
open Filter Metric Set

namespace OEIS_A330450_Proof

open OMA.S_oeis_a330450

/-! ### Section 1: Unsigned Stirling numbers, weights `w`, and rewriting `a n` -/

/-- Unsigned Stirling numbers of the first kind. -/
private def c : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => c n k + n * c n (k + 1)

private lemma c_eq_zero_of_lt : ∀ {n k : ℕ}, n < k → c n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    have h1 : n < k := Nat.lt_of_succ_lt_succ h
    have h2 : n < k + 1 := Nat.lt_succ_of_lt h1
    simp [c, c_eq_zero_of_lt h1, c_eq_zero_of_lt h2]

private lemma neg_one_pow_mul_s : ∀ n k : ℕ,
    (-1 : ℤ) ^ n * s n k = (-1 : ℤ) ^ k * (c n k : ℤ)
  | 0, 0 => by simp [s, c]
  | 0, _ + 1 => by simp [s, c]
  | _ + 1, 0 => by simp [s, c]
  | n + 1, k + 1 => by
    have ih1 := neg_one_pow_mul_s n k
    have ih2 := neg_one_pow_mul_s n (k + 1)
    simp only [s, c, Nat.cast_add, Nat.cast_mul, pow_succ]
    calc
      (-1 : ℤ) ^ n * (-1) * (s n k - (n : ℤ) * s n (k + 1))
          = -((-1 : ℤ) ^ n * s n k) + (n : ℤ) * ((-1 : ℤ) ^ n * s n (k + 1)) := by ring
      _ = -((-1 : ℤ) ^ k * (c n k : ℤ)) + (n : ℤ) * ((-1 : ℤ) ^ k * (-1) * (c n (k + 1) : ℤ)) := by
          rw [ih1, ih2]; ring
      _ = (-1 : ℤ) ^ k * (-1) * ((c n k : ℤ) + (n : ℤ) * (c n (k + 1) : ℤ)) := by ring

/-- Normalized Stirling weights `w n k = c(n, k) * k! / n! = [z^n] (-log(1 - z))^k`. -/
private noncomputable def w (n k : ℕ) : ℝ :=
  (c n k : ℝ) * (k.factorial : ℝ) / (n.factorial : ℝ)

private lemma w_nonneg (n k : ℕ) : 0 ≤ w n k := by
  unfold w; positivity

private lemma w_zero_zero : w 0 0 = 1 := by
  simp [w, c]

private lemma w_eq_zero_of_lt {n k : ℕ} (h : n < k) : w n k = 0 := by
  simp [w, c_eq_zero_of_lt h]

private lemma w_zero_left {k : ℕ} (hk : 0 < k) : w 0 k = 0 :=
  w_eq_zero_of_lt hk

private lemma w_zero_right {n : ℕ} (hn : 0 < n) : w n 0 = 0 := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ m => simp [w, c]

private lemma w_recurrence (n k : ℕ) :
    ((n + 1 : ℕ) : ℝ) * w (n + 1) (k + 1) =
      ((k + 1 : ℕ) : ℝ) * w n k + (n : ℝ) * w n (k + 1) := by
  unfold w
  simp only [c, Nat.cast_add, Nat.cast_mul, Nat.factorial_succ]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

private noncomputable def D (m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (n / m), (-1 : ℝ) ^ (j * m) * (j : ℝ) * w n (j * m)

private noncomputable def W (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, w n k

private lemma W_nonneg (n : ℕ) : 0 ≤ W n :=
  Finset.sum_nonneg fun _ _ => w_nonneg _ _

private lemma sigma_two_div_eq (k : ℕ) (hk : 1 ≤ k) :
    (ArithmeticFunction.sigma 2 k : ℝ) / (k : ℝ) =
      ∑ m ∈ k.divisors, (1 / (m : ℝ)) * ((k / m : ℕ) : ℝ) := by
  rw [ArithmeticFunction.sigma_apply]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun d _ => k / d) ?_ ?_ ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), by omega⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h1 : d₁ * (k / d₁) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
    have h2 : d₂ * (k / d₂) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
    have hk0 : k ≠ 0 := by omega
    have hq0 : k / d₁ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact hk0 h1.symm
    rw [← heq] at h2
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) (h1.trans h2.symm)
  · intro m hm
    refine ⟨k / m, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hm), by omega⟩, ?_⟩
    exact Nat.div_div_self (Nat.dvd_of_mem_divisors hm) (by omega)
  · intro d hd
    have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
    have hk0 : k ≠ 0 := by omega
    have hqm : k / (k / d) = d := Nat.div_div_self hdvd hk0
    rw [hqm]
    have hmul : (d : ℝ) * ((k / d : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    have hqr : ((k / d : ℕ) : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hmul
      exact hkr hmul.symm
    field_simp [hkr, hqr]
    nlinarith [hmul]

private lemma a_eq_sum_D (n : ℕ) :
    (-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ) =
      ∑ m ∈ Finset.Icc 1 n, (1 / (m : ℝ)) * D m n := by
  have h1 : (-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ k * ((ArithmeticFunction.sigma 2 k : ℝ) / (k : ℝ)) * w n k := by
    unfold a w
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkf : ((k - 1).factorial : ℝ) * (k : ℝ) = (k.factorial : ℝ) := by
      have : k * (k - 1).factorial = k.factorial := Nat.mul_factorial_pred (by omega)
      exact_mod_cast (by linarith [mul_comm k (k - 1).factorial])
    have hs : (-1 : ℝ) ^ n * (s n k : ℝ) = (-1 : ℝ) ^ k * (c n k : ℝ) := by
      exact_mod_cast neg_one_pow_mul_s n k
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hkr, hnf]
    calc
      (-1 : ℝ) ^ n * (s n k : ℝ) * ((k - 1).factorial : ℝ) * (k : ℝ)
          = ((-1 : ℝ) ^ n * (s n k : ℝ)) * (((k - 1).factorial : ℝ) * (k : ℝ)) := by ring
      _ = ((-1 : ℝ) ^ k * (c n k : ℝ)) * (k.factorial : ℝ) := by rw [hs, hkf]
      _ = (-1 : ℝ) ^ k * (c n k : ℝ) * (k.factorial : ℝ) := by ring
  rw [h1]
  have h2 : ∑ k ∈ Finset.Icc 1 n,
      (-1 : ℝ) ^ k * ((ArithmeticFunction.sigma 2 k : ℝ) / (k : ℝ)) * w n k =
      ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ k.divisors,
        (1 / (m : ℝ)) * ((-1 : ℝ) ^ k * ((k / m : ℕ) : ℝ) * w n k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [sigma_two_div_eq k (Finset.mem_Icc.mp hk).1, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [h2]
  simp only [D, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨k, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hk1, hkn⟩, ⟨hmk, hk0⟩⟩
    have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hmk (by omega)
    have hmn : m ≤ n := le_trans (Nat.le_of_dvd (by omega) hmk) hkn
    have hq1 : 1 ≤ k / m := Nat.div_pos (Nat.le_of_dvd (by omega) hmk) hm1
    have hqn : k / m ≤ n / m := Nat.div_le_div_right hkn
    exact ⟨⟨hm1, hmn⟩, ⟨hq1, hqn⟩⟩
  · intro ⟨k₁, m₁⟩ hp₁ ⟨k₂, m₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hq⟩
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
    have h1 := Nat.div_mul_cancel hp₁.2.1
    have h2 := Nat.div_mul_cancel hp₂.2.1
    ext
    · dsimp; rw [← h1, ← h2, hq]
    · rfl
  · intro ⟨m, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hm1, hmn⟩, ⟨hj1, hjn⟩⟩
    refine ⟨⟨j * m, m⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hjm1 : 1 ≤ j * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hjmn : j * m ≤ n := by
        calc j * m ≤ (n / m) * m := Nat.mul_le_mul_right m hjn
          _ ≤ n := Nat.div_mul_le_self n m
      exact ⟨⟨hjm1, hjmn⟩, dvd_mul_left m j, by omega⟩
    · simp [Nat.mul_div_cancel j hm1]
  · intro ⟨k, m⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hmul : k / m * m = k := Nat.div_mul_cancel hp.2.1
    dsimp
    rw [hmul]

/-! ### Section 2: `u(z) = -log(1 - z)`, `r₀ = 1 - exp(-1)`, and power series of `u(z)^k` -/

private noncomputable def r₀ : ℝ := 1 - Real.exp (-1)

private noncomputable def u (z : ℂ) : ℂ := -Complex.log (1 - z)

private lemma r₀_pos : 0 < r₀ := by
  unfold r₀
  have : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  linarith

private lemma r₀_lt_one : r₀ < 1 := by
  unfold r₀
  linarith [Real.exp_pos (-1)]

private lemma one_sub_r₀ : 1 - r₀ = Real.exp (-1) := by
  unfold r₀; ring

private lemma r₀_eq_div : r₀ = (Real.exp 1 - 1) / Real.exp 1 := by
  unfold r₀
  rw [Real.exp_neg]
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  field_simp [he]

private lemma exp_one_sub_one_pos : 0 < Real.exp 1 - 1 := by
  have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  linarith

private lemma one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) : (1 - z) ∈ Complex.slitPlane := by
  left
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma u_zero : u 0 = 0 := by
  simp [u]

private lemma u_r₀ : u (r₀ : ℂ) = 1 := by
  unfold u
  have h1 : (1 : ℂ) - (r₀ : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [← one_sub_r₀]; push_cast; ring
  rw [h1, ← Complex.ofReal_log (Real.exp_pos (-1)).le, Real.log_exp]
  simp

private lemma hasDerivAt_u {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt u (1 - z)⁻¹ z := by
  unfold u
  have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub (1 : ℂ)
  have h2 : HasDerivAt Complex.log (1 - z)⁻¹ (1 - z) :=
    Complex.hasDerivAt_log (one_sub_mem_slitPlane hz)
  have h3 : HasDerivAt (fun w : ℂ => -Complex.log (1 - w)) (-((1 - z)⁻¹ * (-1))) z :=
    (h2.comp z h1).neg
  convert h3 using 1
  ring

private lemma differentiableOn_u : DifferentiableOn ℂ u (Metric.ball 0 1) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact (hasDerivAt_u hz).differentiableAt.differentiableWithinAt

private lemma hasDerivAt_u_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => u w ^ (k + 1)) (((k + 1 : ℕ) : ℂ) * u z ^ k * (1 - z)⁻¹) z := by
  have h : HasDerivAt (fun w => u w ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * u z ^ (k + 1 - 1) * (1 - z)⁻¹) z :=
    (hasDerivAt_pow (k + 1) (u z)).comp z (hasDerivAt_u hz)
  simpa [Nat.add_sub_cancel] using h

private lemma hasSum_real_neg_log {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => x ^ n / (n : ℝ)) (-Real.log (1 - x)) := by
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pow_zero, Nat.cast_zero, div_zero, sub_zero]
  refine hlog.congr_fun fun n => ?_
  push_cast
  ring

private lemma norm_u_le {z : ℂ} (hz : ‖z‖ < 1) : ‖u z‖ ≤ -Real.log (1 - ‖z‖) := by
  have h1 : HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (u z) :=
    Complex.hasSum_taylorSeries_neg_log hz
  have h2 : HasSum (fun n : ℕ => ‖z‖ ^ n / (n : ℝ)) (-Real.log (1 - ‖z‖)) :=
    hasSum_real_neg_log (norm_nonneg z) hz
  have hnorm : ∀ n : ℕ, ‖z ^ n / (n : ℂ)‖ = ‖z‖ ^ n / (n : ℝ) := by
    intro n; simp
  calc ‖u z‖ = ‖∑' n : ℕ, z ^ n / (n : ℂ)‖ := by rw [h1.tsum_eq]
    _ ≤ ∑' n : ℕ, ‖z ^ n / (n : ℂ)‖ := norm_tsum_le_tsum_norm (by
        simp_rw [hnorm]; exact h2.summable)
    _ = ∑' n : ℕ, ‖z‖ ^ n / (n : ℝ) := by simp_rw [hnorm]
    _ = -Real.log (1 - ‖z‖) := h2.tsum_eq

private lemma norm_u_lt_one_of_ne_r₀ {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) r₀)
    (hne : z ≠ (r₀ : ℂ)) : ‖u z‖ < 1 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hz1 : ‖z‖ < 1 := lt_of_le_of_lt hz r₀_lt_one
  rcases lt_or_eq_of_le hz with hlt | heq
  · calc ‖u z‖ ≤ -Real.log (1 - ‖z‖) := norm_u_le hz1
      _ < -Real.log (1 - r₀) := by
        rw [neg_lt_neg_iff]
        exact Real.log_lt_log (by linarith [r₀_lt_one]) (by linarith)
      _ = 1 := by rw [one_sub_r₀, Real.log_exp]; ring
  · have hre_lt : z.re < ‖z‖ := by
      rcases lt_or_eq_of_le (Complex.re_le_norm z) with h | h
      · exact h
      · exfalso
        have him0 : z.im = 0 := by
          have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          nlinarith [sq_nonneg z.im]
        apply hne
        apply Complex.ext
        · simp [h, heq]
        · simp [him0]
    have hstrict : ‖z + z ^ 2 / 2‖ < ‖z‖ + ‖z‖ ^ 2 / 2 := by
      have hfac : z + z ^ 2 / 2 = z * (1 + z / 2) := by ring
      rw [hfac, norm_mul]
      have hpos : 0 < ‖z‖ := by rw [heq]; exact r₀_pos
      have h12 : ‖1 + z / 2‖ < 1 + ‖z‖ / 2 := by
        have hsq : ‖1 + z / 2‖ ^ 2 < (1 + ‖z‖ / 2) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          have hnsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re,
            Complex.add_im, Complex.one_im, Complex.div_ofNat_im, zero_add]
          nlinarith
        nlinarith [norm_nonneg (1 + z / 2), norm_nonneg z]
      nlinarith
    have h1 : HasSum (fun n : ℕ => z ^ n / (n : ℂ)) (u z) :=
      Complex.hasSum_taylorSeries_neg_log hz1
    have h1_tail : HasSum (fun n : ℕ => z ^ (n + 3) / ((n + 3 : ℕ) : ℂ))
        (u z - (z + z ^ 2 / 2)) := by
      have hs := (hasSum_nat_add_iff' 3).mpr h1
      have hsum3 : ∑ i ∈ Finset.range 3, z ^ i / (i : ℂ) = z + z ^ 2 / 2 := by
        simp [Finset.sum_range_succ]
      rwa [hsum3] at hs
    have h2 : HasSum (fun n : ℕ => ‖z‖ ^ n / (n : ℝ)) (-Real.log (1 - ‖z‖)) :=
      hasSum_real_neg_log (norm_nonneg z) hz1
    have h2_tail : HasSum (fun n : ℕ => ‖z‖ ^ (n + 3) / ((n + 3 : ℕ) : ℝ))
        (-Real.log (1 - ‖z‖) - (‖z‖ + ‖z‖ ^ 2 / 2)) := by
      have hs := (hasSum_nat_add_iff' 3).mpr h2
      have hsum3 : ∑ i ∈ Finset.range 3, ‖z‖ ^ i / (i : ℝ) = ‖z‖ + ‖z‖ ^ 2 / 2 := by
        simp [Finset.sum_range_succ]
      rwa [hsum3] at hs
    have htail_le : ‖u z - (z + z ^ 2 / 2)‖ ≤ -Real.log (1 - ‖z‖) - (‖z‖ + ‖z‖ ^ 2 / 2) := by
      have hnorm : ∀ n : ℕ, ‖z ^ (n + 3) / ((n + 3 : ℕ) : ℂ)‖ = ‖z‖ ^ (n + 3) / ((n + 3 : ℕ) : ℝ) := by
        intro n; rw [norm_div, norm_pow, Complex.norm_natCast]
      calc ‖u z - (z + z ^ 2 / 2)‖
          = ‖∑' n : ℕ, z ^ (n + 3) / ((n + 3 : ℕ) : ℂ)‖ := by rw [h1_tail.tsum_eq]
        _ ≤ ∑' n : ℕ, ‖z ^ (n + 3) / ((n + 3 : ℕ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact h2_tail.summable)
        _ = ∑' n : ℕ, ‖z‖ ^ (n + 3) / ((n + 3 : ℕ) : ℝ) := by simp_rw [hnorm]
        _ = -Real.log (1 - ‖z‖) - (‖z‖ + ‖z‖ ^ 2 / 2) := h2_tail.tsum_eq
    have hlog1 : -Real.log (1 - ‖z‖) = 1 := by
      rw [heq, one_sub_r₀, Real.log_exp]; ring
    have htri : ‖u z‖ ≤ ‖z + z ^ 2 / 2‖ + ‖u z - (z + z ^ 2 / 2)‖ := by
      calc ‖u z‖ = ‖(z + z ^ 2 / 2) + (u z - (z + z ^ 2 / 2))‖ := by congr 1; ring
        _ ≤ ‖z + z ^ 2 / 2‖ + ‖u z - (z + z ^ 2 / 2)‖ := norm_add_le _ _
    linarith

/-! ### Section 3: Power series helpers & `u(z)^k = ∑' n, w n k * z^n` -/

private lemma iteratedDeriv_const_succ_zero (c₀ : ℂ) (m : ℕ) :
    iteratedDeriv (m + 1) (fun _ : ℂ => c₀) 0 = 0 := by
  have hzero : ∀ k : ℕ, iteratedDeriv k (fun _ : ℂ => (0 : ℂ)) 0 = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ']
      have : deriv (fun _ : ℂ => (0 : ℂ)) = fun _ => (0 : ℂ) := by ext z; simp
      rw [this]; exact ih
  rw [iteratedDeriv_succ']
  have : deriv (fun _ : ℂ => c₀) = fun _ => (0 : ℂ) := by ext z; simp
  rw [this]
  exact hzero m

private lemma iteratedDeriv_u_pow_zero (k : ℕ) :
    ∀ n : ℕ, iteratedDeriv n (fun z : ℂ => u z ^ k) 0 = (n.factorial : ℂ) * (w n k : ℂ) := by
  induction k with
  | zero =>
    intro n
    simp only [pow_zero]
    cases n with
    | zero => simp [w_zero_zero]
    | succ m =>
      rw [iteratedDeriv_const_succ_zero 1 m, w_zero_right (Nat.succ_pos m)]
      simp
  | succ k ih =>
    have hev : (fun z : ℂ => (1 - z) * deriv (fun t => u t ^ (k + 1)) z) =ᶠ[nhds 0]
        (fun z : ℂ => ((k + 1 : ℕ) : ℂ) * u z ^ k) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [(hasDerivAt_u_pow k hz).deriv]
      have h1z : (1 : ℂ) - z ≠ 0 := by
        intro h0
        have : z = 1 := by linear_combination -h0
        rw [this, norm_one] at hz
        exact lt_irrefl 1 hz
      field_simp [h1z]
    have hdiff_pow : DifferentiableOn ℂ (fun z => u z ^ (k + 1)) (Metric.ball 0 1) :=
      differentiableOn_u.pow (k + 1)
    have hcd_deriv : ∀ m : ℕ, ContDiffAt ℂ m (deriv (fun z => u z ^ (k + 1))) 0 := by
      intro m
      have hana : AnalyticAt ℂ (fun z => u z ^ (k + 1)) 0 :=
        hdiff_pow.analyticAt (Metric.ball_mem_nhds 0 zero_lt_one)
      exact hana.deriv.contDiffAt.of_le le_top
    have hrec : ∀ n : ℕ,
        iteratedDeriv (n + 1) (fun z => u z ^ (k + 1)) 0 -
          (n : ℂ) * iteratedDeriv n (fun z => u z ^ (k + 1)) 0 =
        ((k + 1 : ℕ) : ℂ) * iteratedDeriv n (fun z => u z ^ k) 0 := by
      intro n
      have h1 : iteratedDeriv n (fun z : ℂ => (1 - z) * deriv (fun t => u t ^ (k + 1)) z) 0 =
          iteratedDeriv n (fun z : ℂ => ((k + 1 : ℕ) : ℂ) * u z ^ k) 0 :=
        hev.iteratedDeriv_eq n
      rw [iteratedDeriv_const_mul_field] at h1
      rw [← h1]
      have hcd_lin : ContDiffAt ℂ n (fun z : ℂ => (1 : ℂ) - z) 0 :=
        (contDiff_const.sub contDiff_id).contDiffAt
      have hmul := iteratedDeriv_mul hcd_lin (hcd_deriv n)
      change _ = iteratedDeriv n ((fun z : ℂ => 1 - z) * deriv (fun t => u t ^ (k + 1))) 0
      rw [hmul]
      have hlin0 : iteratedDeriv 0 (fun z : ℂ => (1 : ℂ) - z) 0 = 1 := by simp
      have hlin1 : iteratedDeriv 1 (fun z : ℂ => (1 : ℂ) - z) 0 = -1 := by
        rw [iteratedDeriv_one]
        exact ((hasDerivAt_id (0 : ℂ)).const_sub (1 : ℂ)).deriv.trans (by ring)
      have hlin2 : ∀ i : ℕ, 2 ≤ i → iteratedDeriv i (fun z : ℂ => (1 : ℂ) - z) 0 = 0 := by
        intro i hi
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
        rw [iteratedDeriv_succ']
        have : deriv (fun z : ℂ => (1 : ℂ) - z) = fun _ => (-1 : ℂ) := by
          ext z
          exact ((hasDerivAt_id z).const_sub (1 : ℂ)).deriv.trans (by ring)
        rw [this, iteratedDeriv_const_succ_zero (-1) j]
      cases n with
      | zero =>
        simp [hlin0, iteratedDeriv_succ']
      | succ m =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest : ∑ j ∈ Finset.range m,
            (((m + 1).choose (j + 2) : ℕ) : ℂ) * iteratedDeriv (j + 2) (fun z : ℂ => 1 - z) 0 *
              iteratedDeriv (m + 1 - (j + 2)) (deriv (fun t => u t ^ (k + 1))) 0 = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hlin2 (j + 2) (by omega)]; ring
        rw [hrest, zero_add, hlin0, hlin1]
        simp only [zero_add, Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero,
          Nat.add_sub_cancel, Nat.cast_one, one_mul, mul_neg, mul_one, ← iteratedDeriv_succ']
        ring
    intro n
    induction n with
    | zero =>
      simp [u_zero, w_zero_left (Nat.succ_pos k)]
    | succ n ihn =>
      have hr := hrec n
      rw [ihn, ih n] at hr
      have hw : (((n + 1 : ℕ) : ℂ) * (w (n + 1) (k + 1) : ℂ)) =
          ((k + 1 : ℕ) : ℂ) * (w n k : ℂ) + (n : ℂ) * (w n (k + 1) : ℂ) := by
        exact_mod_cast w_recurrence n k
      have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
        exact_mod_cast Nat.factorial_succ n
      rw [hfac]
      calc iteratedDeriv (n + 1) (fun z => u z ^ (k + 1)) 0
          = (n : ℂ) * ((n.factorial : ℂ) * (w n (k + 1) : ℂ)) +
              ((k + 1 : ℕ) : ℂ) * ((n.factorial : ℂ) * (w n k : ℂ)) := by linear_combination hr
        _ = (n.factorial : ℂ) * (((k + 1 : ℕ) : ℂ) * (w n k : ℂ) +
              (n : ℂ) * (w n (k + 1) : ℂ)) := by ring
        _ = (n.factorial : ℂ) * (((n + 1 : ℕ) : ℂ) * (w (n + 1) (k + 1) : ℂ)) := by rw [← hw]
        _ = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) * (w (n + 1) (k + 1) : ℂ) := by ring

private lemma hasSum_w_mul_pow (k : ℕ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (w n k : ℂ) * z ^ n) (u z ^ k) := by
  obtain ⟨R_real, hR1, hR2⟩ := exists_between hz
  have hR_pos : 0 < R_real := lt_of_le_of_lt (norm_nonneg z) hR1
  let R : NNReal := ⟨R_real, hR_pos.le⟩
  have hdiff : DifferentiableOn ℂ (fun t => u t ^ k) (Metric.closedBall 0 (R : ℝ)) := by
    refine (differentiableOn_u.pow k).mono ?_
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt ht hR2
  have hfps := hdiff.hasFPowerSeriesOnBall (by exact_mod_cast hR_pos : (0 : NNReal) < R)
  have hz_mem : z ∈ Metric.eball (0 : ℂ) (R : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right]
    have hnn : ‖z‖₊ < R := by exact_mod_cast hR1
    simpa [enorm_eq_nnnorm] using (ENNReal.coe_lt_coe.mpr hnn)
  have hsum := hfps.hasSum hz_mem
  simp only [zero_add] at hsum
  refine hsum.congr_fun fun n => ?_
  have hml : (cauchyPowerSeries (fun t => u t ^ k) 0 R n) (fun _ => z) =
      z ^ n * (cauchyPowerSeries (fun t => u t ^ k) 0 R n) (fun _ => 1) := by
    have := (cauchyPowerSeries (fun t => u t ^ k) 0 R n).map_smul_univ (fun _ => z) (fun _ => (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hfac := hfps.factorial_smul (1 : ℂ) n
  rw [← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_u_pow_zero k n] at hfac
  have hnf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcoeff : (cauchyPowerSeries (fun t => u t ^ k) 0 R n) (fun _ => 1) = (w n k : ℂ) := by
    rw [nsmul_eq_mul] at hfac
    exact mul_left_cancel₀ hnf hfac
  rw [hml, hcoeff, mul_comm]

private lemma hasSum_w_mul_pow_real (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => w n k * x ^ n) ((-Real.log (1 - x)) ^ k) := by
  have hz : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx0]; exact hx1
  have hC := hasSum_w_mul_pow k hz
  have hu : u (x : ℂ) = ((-Real.log (1 - x) : ℝ) : ℂ) := by
    unfold u
    have h1 : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_log (by linarith)]
    simp
  rw [hu, ← Complex.ofReal_pow] at hC
  have hre := Complex.hasSum_re hC
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using hre

/-- Construct `HasFPowerSeriesOnBall` from a scalar power series `HasSum` on `ball 0 r`. -/
private lemma hasFPowerSeriesOnBall_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} (_hr : 0 < r)
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n => a n * z ^ n) (f z)) :
    ∀ {r' : NNReal}, 0 < r' → (r' : ℝ) < r →
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 r' := by
  intro r' hr'0 hr'lt
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hnorm_p : ∀ n : ℕ, ‖p n‖ ≤ ‖a n‖ := by
    intro n
    refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (a n)) fun m => ?_
    simp only [p, FormalMultilinearSeries.ofScalars, smul_apply, smul_eq_mul, norm_mul]
    rw [ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_eq_map, ← Fin.prod_univ_def,
      norm_prod, mul_comm]
  have hmem : ((r' : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r'.coe_nonneg]
    exact hr'lt
  have htr : Tendsto (fun n => ‖a n‖ * (r' : ℝ) ^ n) atTop (nhds 0) := by
    have h1 := (hsum _ hmem).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at h1
    refine h1.congr fun n => ?_
    simp [Complex.norm_real, Real.norm_of_nonneg r'.coe_nonneg]
  have htp : Tendsto (fun n => ‖p n‖ * (r' : ℝ) ^ n) atTop (nhds 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) htr
    exact mul_le_mul_of_nonneg_right (hnorm_p n) (by positivity)
  have hrad : (r' : ENNReal) ≤ p.radius :=
    FormalMultilinearSeries.le_radius_of_tendsto p htp
  refine ⟨hrad, by exact_mod_cast hr'0, ?_⟩
  intro y hy
  rw [Metric.mem_eball, edist_zero_right] at hy
  have hyn : ‖y‖ < r := by
    have : (‖y‖₊ : ENNReal) < (r' : ENNReal) := by simpa [enorm_eq_nnnorm] using hy
    exact lt_trans (by exact_mod_cast this) hr'lt
  have hsy := hsum y (by rw [Metric.mem_ball, dist_zero_right]; exact hyn)
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hsy

/-- If `f` is holomorphic on `closedBall 0 R` with `R > r₀` and equals `∑' n, a n * z^n` on
`ball 0 r₀`, then `a n * r₀^n → 0`. -/
private lemma coeff_mul_r₀_pow_tendsto_zero {f : ℂ → ℂ} {a : ℕ → ℂ} {R : ℝ}
    (hR : r₀ < R)
    (hdiff : DifferentiableOn ℂ f (Metric.closedBall 0 R))
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) r₀, HasSum (fun n => a n * z ^ n) (f z)) :
    Tendsto (fun n => a n * (r₀ : ℂ) ^ n) atTop (nhds 0) := by
  have hR_pos : 0 < R := lt_trans r₀_pos hR
  let RNN : NNReal := ⟨R, hR_pos.le⟩
  have hfps_cauchy : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 RNN) 0 RNN :=
    hdiff.hasFPowerSeriesOnBall (by exact_mod_cast hR_pos : (0 : NNReal) < RNN)
  let r' : NNReal := ⟨r₀ / 2, by linarith [r₀_pos]⟩
  have hfps_a : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 r' :=
    hasFPowerSeriesOnBall_of_hasSum r₀_pos hsum (by change (0 : ℝ) < r₀ / 2; linarith [r₀_pos])
      (by change r₀ / 2 < r₀; linarith [r₀_pos])
  have heq_p : cauchyPowerSeries f 0 RNN = FormalMultilinearSeries.ofScalars ℂ a :=
    hfps_cauchy.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps_a.hasFPowerSeriesAt
  have hr0_mem : (r₀ : ℂ) ∈ Metric.eball (0 : ℂ) (RNN : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right]
    have hnn : ‖(r₀ : ℂ)‖₊ < RNN := by
      change ‖(r₀ : ℂ)‖ < R
      rw [Complex.norm_real, Real.norm_of_nonneg r₀_pos.le]
      exact hR
    simpa [enorm_eq_nnnorm] using (ENNReal.coe_lt_coe.mpr hnn)
  have hsum_r0 := hfps_cauchy.hasSum hr0_mem
  rw [heq_p] at hsum_r0
  have h0 := hsum_r0.summable.tendsto_atTop_zero
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using h0

/-- Compactness lemma: a continuous function on `ball 0 1` that is nonzero on `closedBall 0 r₀`
is nonzero on `closedBall 0 R` for some `R` with `r₀ < R < 1`. -/
private lemma exists_closedBall_ne_zero {φ : ℂ → ℂ}
    (hcont : ContinuousOn φ (Metric.ball 0 1))
    (hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, φ z ≠ 0) :
    ∃ R : ℝ, r₀ < R ∧ R < 1 ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R, φ z ≠ 0 := by
  by_contra h
  push Not at h
  have hex : ∀ n : ℕ, ∃ z ∈ Metric.closedBall (0 : ℂ) (r₀ + (1 - r₀) / (n + 2)), φ z = 0 := by
    intro n
    have h1 : r₀ < r₀ + (1 - r₀) / (n + 2) := by
      have : 0 < (1 - r₀) / ((n : ℝ) + 2) := div_pos (by linarith [r₀_lt_one]) (by positivity)
      linarith
    have h2 : r₀ + (1 - r₀) / (n + 2) < 1 := by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlt : (1 - r₀) / ((n : ℝ) + 2) < 1 - r₀ := by
        rw [div_lt_iff₀ hpos]; nlinarith [r₀_lt_one]
      linarith
    exact h _ h1 h2
  choose z hz_mem hz_zero using hex
  have hsub : ∀ n : ℕ, z n ∈ Metric.closedBall (0 : ℂ) ((r₀ + 1) / 2) := by
    intro n
    have hm := hz_mem n
    rw [Metric.mem_closedBall, dist_zero_right] at hm ⊢
    have hle : (1 - r₀) / ((n : ℝ) + 2) ≤ (1 - r₀) / 2 :=
      div_le_div_of_nonneg_left (by linarith [r₀_lt_one]) (by norm_num) (by linarith)
    linarith
  obtain ⟨z₀, _, ψ, hψ_mono, hψ_tendsto⟩ :=
    (isCompact_closedBall (0 : ℂ) ((r₀ + 1) / 2)).tendsto_subseq hsub
  have hz₀_r0 : z₀ ∈ Metric.closedBall (0 : ℂ) r₀ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlim_norm : Tendsto (fun n => ‖z (ψ n)‖) atTop (nhds ‖z₀‖) := hψ_tendsto.norm
    have hlim_ub : Tendsto (fun n => r₀ + (1 - r₀) / ((ψ n : ℝ) + 2)) atTop (nhds r₀) := by
      have hdiv : Tendsto (fun n => (1 - r₀) / ((ψ n : ℝ) + 2)) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      simpa using tendsto_const_nhds.add hdiv
    exact le_of_tendsto_of_tendsto hlim_norm hlim_ub (Eventually.of_forall fun n => by
      have hm := hz_mem (ψ n)
      rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm)
  have hz₀_ball : z₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz₀_r0
    exact lt_of_le_of_lt hz₀_r0 r₀_lt_one
  have hcont_at : ContinuousAt φ z₀ :=
    hcont.continuousAt (Metric.isOpen_ball.mem_nhds hz₀_ball)
  have hφ_lim : Tendsto (fun n => φ (z (ψ n))) atTop (nhds (φ z₀)) :=
    hcont_at.tendsto.comp hψ_tendsto
  have hφ_zero : φ z₀ = 0 := tendsto_nhds_unique hφ_lim (by simp [hz_zero])
  exact hne z₀ hz₀_r0 hφ_zero

/-! ### Section 4: Generating functions `G m z` for `D m n` and `W_gf z` for `W n` -/

private lemma summable_nat_add_one_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * r ^ n) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    simp only [Finset.mem_singleton] at hn
    simp [zero_pow hn]
  · let c : ℝ := (1 - r) / (2 * r)
    have hc_pos : 0 < c := div_pos (by linarith) (by linarith)
    have hcr : (1 + c) * r = (1 + r) / 2 := by
      dsimp [c]; field_simp [hr_pos.ne']; ring
    have hq_nonneg : 0 ≤ (1 + r) / 2 := by linarith
    have hq_lt : (1 + r) / 2 < 1 := by linarith
    have hgeom : Summable (fun n : ℕ => (1 + 1 / c) * ((1 + r) / 2) ^ n) :=
      (summable_geometric_of_lt_one hq_nonneg hq_lt).mul_left _
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
    have hbern : 1 + (n : ℝ) * c ≤ (1 + c) ^ n := one_add_mul_le_pow (by linarith) n
    have hn_le : (n : ℝ) ≤ (1 / c) * (1 + c) ^ n := by
      have : (n : ℝ) * c ≤ (1 + c) ^ n := by linarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc_pos]
      exact this
    have h1_le : (1 : ℝ) ≤ (1 + c) ^ n := one_le_pow₀ (by linarith)
    have hmul : ((n + 1 : ℕ) : ℝ) * r ^ n ≤ (1 + 1 / c) * ((1 + c) * r) ^ n := by
      rw [mul_pow, Nat.cast_add, Nat.cast_one]
      have hsum_le : (n : ℝ) + 1 ≤ (1 + 1 / c) * (1 + c) ^ n := by nlinarith
      calc ((n : ℝ) + 1) * r ^ n
          ≤ ((1 + 1 / c) * (1 + c) ^ n) * r ^ n := mul_le_mul_of_nonneg_right hsum_le (by positivity)
        _ = (1 + 1 / c) * ((1 + c) ^ n * r ^ n) := by ring
    rwa [hcr] at hmul

private lemma summable_nat_mul_pow_real {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (summable_nat_add_one_mul_pow_real hr0 hr1)
  have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  exact mul_le_mul_of_nonneg_right this (by positivity)

private lemma hasSum_one_div_one_sub_sq {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * t ^ n) (1 / (1 - t) ^ 2) := by
  have hsumm_norm : Summable (fun n : ℕ => ‖((n + 1 : ℕ) : ℂ) * t ^ n‖) := by
    have h := summable_nat_add_one_mul_pow_real (norm_nonneg t) ht
    refine h.congr fun n => ?_
    rw [norm_mul, norm_pow, Complex.norm_natCast]
  have hsumm : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * t ^ n) :=
    Summable.of_norm hsumm_norm
  rw [hsumm.hasSum_iff_tendsto_nat]
  have hid : ∀ N : ℕ, (1 - t) ^ 2 * ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) * t ^ k =
      1 - ((N + 1 : ℕ) : ℂ) * t ^ N + (N : ℂ) * t ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h1t : (1 : ℂ) - t ≠ 0 := by
    intro h0
    have : t = 1 := by linear_combination -h0
    rw [this, norm_one] at ht
    exact lt_irrefl 1 ht
  have h1t2 : (1 - t) ^ 2 ≠ 0 := pow_ne_zero 2 h1t
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) * t ^ k =
      (1 - ((N + 1 : ℕ) : ℂ) * t ^ N + (N : ℂ) * t ^ (N + 1)) / (1 - t) ^ 2 := by
    intro N
    rw [eq_div_iff h1t2, mul_comm]
    exact hid N
  simp_rw [hpart]
  have ht1 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℂ) * t ^ N) atTop (nhds 0) :=
    hsumm.tendsto_atTop_zero
  have ht2 : Tendsto (fun N : ℕ => (N : ℂ) * t ^ (N + 1)) atTop (nhds 0) := by
    have hsumm2 : Summable (fun N : ℕ => (N : ℂ) * t ^ N) := by
      refine Summable.of_norm ?_
      refine (summable_nat_mul_pow_real (norm_nonneg t) ht).congr fun n => ?_
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h := hsumm2.tendsto_atTop_zero.mul_const t
    rw [zero_mul] at h
    refine h.congr fun N => ?_
    rw [pow_succ]; ring
  have hnum : Tendsto (fun N : ℕ => 1 - ((N + 1 : ℕ) : ℂ) * t ^ N + (N : ℂ) * t ^ (N + 1))
      atTop (nhds (1 - 0 + 0)) := (tendsto_const_nhds.sub ht1).add ht2
  simpa using hnum.div_const ((1 - t) ^ 2)

private lemma hasSum_nat_mul_pow {t : ℂ} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℕ => (j : ℂ) * t ^ j) (t / (1 - t) ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (hasSum_one_div_one_sub_sq ht).mul_left t
  have hsum_eq : t * (1 / (1 - t) ^ 2) = t / (1 - t) ^ 2 := by ring
  rw [hsum_eq] at h
  refine h.congr_fun fun n => ?_
  rw [pow_succ']
  ring

private noncomputable def G (m : ℕ) (z : ℂ) : ℂ :=
  if Even m then u z ^ m / (1 - u z ^ m) ^ 2 else -u z ^ m / (1 + u z ^ m) ^ 2

private lemma hasSum_D_mul_pow {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₀) :
    HasSum (fun n : ℕ => (D m n : ℂ) * z ^ n) (G m z) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz1 : ‖z‖ < 1 := lt_trans hz r₀_lt_one
  let ρ : ℝ := -Real.log (1 - ‖z‖)
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    have : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [norm_nonneg z])
    linarith
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    have : Real.log (1 - r₀) < Real.log (1 - ‖z‖) :=
      Real.log_lt_log (by linarith [r₀_lt_one]) (by linarith)
    rw [one_sub_r₀, Real.log_exp] at this
    linarith
  have hu_le : ‖u z‖ ≤ ρ := norm_u_le hz1
  have hu_lt : ‖u z‖ < 1 := lt_of_le_of_lt hu_le hρ1
  -- Double series `F (j, n) = (-1)^(j * m) * j * w n (j * m) * z ^ n`
  let F : ℕ × ℕ → ℂ := fun p =>
    (-1 : ℂ) ^ (p.1 * m) * (p.1 : ℂ) * (w p.2 (p.1 * m) : ℂ) * z ^ p.2
  have hF_norm : ∀ p : ℕ × ℕ, ‖F p‖ = (p.1 : ℝ) * w p.2 (p.1 * m) * ‖z‖ ^ p.2 := by
    intro ⟨j, n⟩
    simp only [F, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (w_nonneg n (j * m))]
  have hsumm_norm : Summable (fun p : ℕ × ℕ => ‖F p‖) := by
    simp_rw [hF_norm]
    rw [summable_prod_of_nonneg (fun p => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (w_nonneg _ _))
      (pow_nonneg (norm_nonneg _) _))]
    refine ⟨fun j => ?_, ?_⟩
    · exact ((hasSum_w_mul_pow_real (j * m) (norm_nonneg z) hz1).summable.mul_left (j : ℝ)).congr
        fun n => (mul_assoc _ _ _).symm
    · have hts : ∀ j : ℕ, ∑' n : ℕ, (j : ℝ) * w n (j * m) * ‖z‖ ^ n = (j : ℝ) * (ρ ^ m) ^ j := by
        intro j
        have h := (hasSum_w_mul_pow_real (j * m) (norm_nonneg z) hz1).mul_left (j : ℝ)
        have h' : HasSum (fun n : ℕ => (j : ℝ) * w n (j * m) * ‖z‖ ^ n) ((j : ℝ) * ρ ^ (j * m)) :=
          h.congr_fun fun n => by ring
        rw [h'.tsum_eq, mul_comm j m, pow_mul]
      simp_rw [hts]
      have hρm1 : ρ ^ m < 1 := pow_lt_one₀ hρ0 hρ1 (by omega)
      exact summable_nat_mul_pow_real (pow_nonneg hρ0 m) hρm1
  have hsumm_F : Summable F := Summable.of_norm hsumm_norm
  have hcomm : ∑' n : ℕ, ∑' j : ℕ, F (j, n) = ∑' j : ℕ, ∑' n : ℕ, F (j, n) :=
    Summable.tsum_comm' (f := fun j n => F (j, n)) hsumm_F
      (fun j => Summable.of_norm (by
        simp_rw [hF_norm]
        exact ((hasSum_w_mul_pow_real (j * m) (norm_nonneg z) hz1).summable.mul_left (j : ℝ)).congr
          fun n => (mul_assoc _ _ _).symm))
      (fun n => summable_of_ne_finset_zero (s := Finset.Icc 1 (n / m)) fun j hj => by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hj
        rcases hj with hj0 | hjgt
        · have : j = 0 := by omega
          subst this; simp [F]
        · simp [F, w_eq_zero_of_lt (Nat.lt_mul_of_div_lt hjgt hm)])
  -- Evaluate `∑' j, F (j, n) = (D m n : ℂ) * z ^ n`
  have hinner_n : ∀ n : ℕ, ∑' j : ℕ, F (j, n) = (D m n : ℂ) * z ^ n := by
    intro n
    have hfin : ∑' j : ℕ, F (j, n) = ∑ j ∈ Finset.Icc 1 (n / m), F (j, n) := by
      refine tsum_eq_sum fun j hj => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hj
      rcases hj with hj0 | hjgt
      · have : j = 0 := by omega
        subst this; simp [F]
      · have hlt : n < j * m := Nat.lt_mul_of_div_lt hjgt hm
        simp [F, w_eq_zero_of_lt hlt]
    rw [hfin]
    unfold D
    push_cast
    rw [Finset.sum_mul]
  -- Evaluate `∑' j, ∑' n, F (j, n) = G m z`
  have hinner_j : ∀ j : ℕ, ∑' n : ℕ, F (j, n) = (j : ℂ) * ((-1 : ℂ) ^ m * u z ^ m) ^ j := by
    intro j
    have h := (hasSum_w_mul_pow (j * m) hz1).mul_left ((-1 : ℂ) ^ (j * m) * (j : ℂ))
    have h' : HasSum (fun n : ℕ => F (j, n)) ((-1 : ℂ) ^ (j * m) * (j : ℂ) * u z ^ (j * m)) :=
      h.congr_fun fun n => by simp [F, mul_assoc]
    rw [h'.tsum_eq]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m j]
    ring
  have houter : HasSum (fun j : ℕ => ∑' n : ℕ, F (j, n)) (G m z) := by
    simp_rw [hinner_j]
    let t : ℂ := (-1 : ℂ) ^ m * u z ^ m
    have ht : ‖t‖ < 1 := by
      dsimp [t]
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      exact pow_lt_one₀ (norm_nonneg (u z)) hu_lt (by omega)
    have hs := hasSum_nat_mul_pow ht
    have hGeq : t / (1 - t) ^ 2 = G m z := by
      unfold G
      by_cases hev : Even m
      · rw [if_pos hev]
        have h1 : (-1 : ℂ) ^ m = 1 := hev.neg_one_pow
        dsimp [t]; rw [h1, one_mul]
      · rw [if_neg hev]
        have hodd : Odd m := Nat.not_even_iff_odd.mp hev
        have h1 : (-1 : ℂ) ^ m = -1 := hodd.neg_one_pow
        dsimp [t]; rw [h1]; ring
    rwa [hGeq] at hs
  have hsumm_n : Summable (fun n : ℕ => ∑' j : ℕ, F (j, n)) := by
    have hswap := (summable_prod_of_nonneg (fun p : ℕ × ℕ => norm_nonneg (F (p.2, p.1)))).mp
      hsumm_norm.prod_symm
    refine Summable.of_norm_bounded hswap.2 fun n => ?_
    exact norm_tsum_le_tsum_norm (hswap.1 n)
  have hsum_n : HasSum (fun n : ℕ => ∑' j : ℕ, F (j, n)) (G m z) := by
    rw [← houter.tsum_eq, ← hcomm]
    exact hsumm_n.hasSum
  simpa [hinner_n] using hsum_n

private lemma hasSum_W_mul_pow {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r₀) :
    HasSum (fun n : ℕ => (W n : ℂ) * z ^ n) (u z / (1 - u z)) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz1 : ‖z‖ < 1 := lt_trans hz r₀_lt_one
  let ρ : ℝ := -Real.log (1 - ‖z‖)
  have hρ0 : 0 ≤ ρ := by
    dsimp [ρ]
    have : Real.log (1 - ‖z‖) ≤ 0 := Real.log_nonpos (by linarith) (by linarith [norm_nonneg z])
    linarith
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    have : Real.log (1 - r₀) < Real.log (1 - ‖z‖) :=
      Real.log_lt_log (by linarith [r₀_lt_one]) (by linarith)
    rw [one_sub_r₀, Real.log_exp] at this
    linarith
  have hu_lt : ‖u z‖ < 1 := lt_of_le_of_lt (norm_u_le hz1) hρ1
  let F : ℕ × ℕ → ℂ := fun p =>
    if p.1 = 0 then 0 else (w p.2 p.1 : ℂ) * z ^ p.2
  have hF_norm : ∀ p : ℕ × ℕ, ‖F p‖ = if p.1 = 0 then 0 else w p.2 p.1 * ‖z‖ ^ p.2 := by
    intro ⟨k, n⟩
    by_cases hk : k = 0 <;> simp [F, hk, Real.norm_of_nonneg (w_nonneg n k)]
  have hsumm_norm : Summable (fun p : ℕ × ℕ => ‖F p‖) := by
    simp_rw [hF_norm]
    rw [summable_prod_of_nonneg (fun p => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (w_nonneg _ _) (pow_nonneg (norm_nonneg _) _))]
    refine ⟨fun k => ?_, ?_⟩
    · by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte]
        exact (hasSum_w_mul_pow_real k (norm_nonneg z) hz1).summable
    · have hts : ∀ k : ℕ, (∑' n : ℕ, if k = 0 then 0 else w n k * ‖z‖ ^ n) =
          if k = 0 then 0 else ρ ^ k := by
        intro k
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          exact (hasSum_w_mul_pow_real k (norm_nonneg z) hz1).tsum_eq
      simp_rw [hts]
      refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_)
        (summable_geometric_of_lt_one hρ0 hρ1)
      split_ifs <;> [exact pow_nonneg hρ0 k; exact le_rfl]
  have hsumm_F : Summable F := Summable.of_norm hsumm_norm
  have hcomm : ∑' n : ℕ, ∑' k : ℕ, F (k, n) = ∑' k : ℕ, ∑' n : ℕ, F (k, n) :=
    Summable.tsum_comm' (f := fun k n => F (k, n)) hsumm_F
      (fun k => Summable.of_norm (by
        simp_rw [hF_norm]
        by_cases hk : k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          exact (hasSum_w_mul_pow_real k (norm_nonneg z) hz1).summable))
      (fun n => summable_of_ne_finset_zero (s := Finset.Icc 1 n) fun k hk => by
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        rcases hk with hk0 | hkgt
        · have : k = 0 := by omega
          simp [F, this]
        · by_cases h0 : k = 0
          · simp [F, h0]
          · simp [F, h0, w_eq_zero_of_lt hkgt])
  have hinner_n : ∀ n : ℕ, ∑' k : ℕ, F (k, n) = (W n : ℂ) * z ^ n := by
    intro n
    have hfin : ∑' k : ℕ, F (k, n) = ∑ k ∈ Finset.Icc 1 n, F (k, n) := by
      refine tsum_eq_sum fun k hk => ?_
      simp only [Finset.mem_Icc, not_and_or, not_le] at hk
      rcases hk with hk0 | hkgt
      · have : k = 0 := by omega
        simp [F, this]
      · by_cases h0 : k = 0
        · simp [F, h0]
        · simp [F, h0, w_eq_zero_of_lt hkgt]
    rw [hfin]
    unfold W
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [F, hk0]
  have hinner_k : ∀ k : ℕ, ∑' n : ℕ, F (k, n) = if k = 0 then 0 else u z ^ k := by
    intro k
    by_cases hk : k = 0
    · simp [F, hk]
    · simp only [F, hk, ↓reduceIte]
      exact (hasSum_w_mul_pow k hz1).tsum_eq
  have houter : HasSum (fun k : ℕ => ∑' n : ℕ, F (k, n)) (u z / (1 - u z)) := by
    simp_rw [hinner_k]
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false]
    have h := (hasSum_geometric_of_norm_lt_one hu_lt).mul_left (u z)
    have hsum_eq : u z * (1 - u z)⁻¹ = u z / (1 - u z) := by ring
    rw [hsum_eq] at h
    refine h.congr_fun fun k => ?_
    rw [pow_succ']
  have hsumm_n : Summable (fun n : ℕ => ∑' k : ℕ, F (k, n)) := by
    have hswap := (summable_prod_of_nonneg (fun p : ℕ × ℕ => norm_nonneg (F (p.2, p.1)))).mp
      hsumm_norm.prod_symm
    refine Summable.of_norm_bounded hswap.2 fun n => ?_
    exact norm_tsum_le_tsum_norm (hswap.1 n)
  have hsum_n : HasSum (fun n : ℕ => ∑' k : ℕ, F (k, n)) (u z / (1 - u z)) := by
    rw [← houter.tsum_eq, ← hcomm]
    exact hsumm_n.hasSum
  simpa [hinner_n] using hsum_n

/-! ### Section 5: Double-pole asymptotic for `D m n` and single-pole bound for `W n` -/

private noncomputable def g (z : ℂ) : ℂ :=
  dslope (fun t : ℂ => 1 - u t) (r₀ : ℂ) z

private lemma differentiableOn_g : DifferentiableOn ℂ g (Metric.ball 0 1) := by
  have hr0_mem : Metric.ball (0 : ℂ) 1 ∈ nhds (r₀ : ℂ) := by
    refine Metric.isOpen_ball.mem_nhds ?_
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r₀_pos.le]
    exact r₀_lt_one
  rw [show g = dslope (fun t : ℂ => 1 - u t) (r₀ : ℂ) from rfl,
    Complex.differentiableOn_dslope hr0_mem]
  exact (differentiableOn_const 1).sub differentiableOn_u

private lemma g_r₀ : g (r₀ : ℂ) = -(Real.exp 1 : ℂ) := by
  unfold g
  rw [dslope_same]
  have hr0_norm : ‖(r₀ : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg r₀_pos.le]; exact r₀_lt_one
  have hd : HasDerivAt (fun t : ℂ => 1 - u t) (-(1 - (r₀ : ℂ))⁻¹) (r₀ : ℂ) := by
    simpa using (hasDerivAt_u hr0_norm).const_sub (1 : ℂ)
  rw [hd.deriv]
  have h1r0 : (1 : ℂ) - (r₀ : ℂ) = ((Real.exp (-1) : ℝ) : ℂ) := by
    rw [← one_sub_r₀]; push_cast; ring
  rw [h1r0, Real.exp_neg]
  push_cast
  simp

private lemma mul_g_eq {z : ℂ} (hz : z ≠ (r₀ : ℂ)) : (z - (r₀ : ℂ)) * g z = 1 - u z := by
  unfold g
  rw [dslope_of_ne _ hz, slope_def_field, u_r₀, sub_self, sub_zero, mul_div_cancel₀ _ (sub_ne_zero.mpr hz)]

private lemma g_ne_zero_on_closedBall : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, g z ≠ 0 := by
  intro z hz
  by_cases hzr : z = (r₀ : ℂ)
  · rw [hzr, g_r₀, neg_ne_zero, Complex.ofReal_ne_zero]
    exact (Real.exp_pos 1).ne'
  · intro h0
    have hmul := mul_g_eq hzr
    rw [h0, mul_zero] at hmul
    have hu1 : u z = 1 := by linear_combination hmul
    have hlt := norm_u_lt_one_of_ne_r₀ hz hzr
    rw [hu1, norm_one] at hlt
    exact lt_irrefl 1 hlt

private lemma exists_W_le : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, W n ≤ C * r₀⁻¹ ^ n := by
  obtain ⟨R, hR_gt, hR_lt, hg_ne⟩ :=
    exists_closedBall_ne_zero differentiableOn_g.continuousOn g_ne_zero_on_closedBall
  have hR_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hR_lt
  let F_W : ℂ → ℂ := fun z => u z / g z
  have hdiff_FW : DifferentiableOn ℂ F_W (Metric.closedBall 0 R) :=
    (differentiableOn_u.mono hR_sub).div (differentiableOn_g.mono hR_sub) hg_ne
  let H_W : ℂ → ℂ := dslope F_W (r₀ : ℂ)
  have hr0_nhds : Metric.closedBall (0 : ℂ) R ∈ nhds (r₀ : ℂ) := by
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r₀_pos.le]
    exact hR_gt
  have hdiff_HW : DifferentiableOn ℂ H_W (Metric.closedBall 0 R) :=
    (Complex.differentiableOn_dslope hr0_nhds).mpr hdiff_FW
  let B : ℂ := -F_W (r₀ : ℂ) / (r₀ : ℂ)
  have hsum_HW : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      HasSum (fun n : ℕ => ((W n : ℂ) - B * (r₀ : ℂ)⁻¹ ^ n) * z ^ n) (H_W z) := by
    intro z hz
    have hW := hasSum_W_mul_pow hz
    have hzr : ‖z / (r₀ : ℂ)‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r₀_pos.le, div_lt_one r₀_pos]
      exact hz
    have hB := (hasSum_geometric_of_norm_lt_one hzr).mul_left B
    have hsub := hW.sub hB
    have hne : z ≠ (r₀ : ℂ) := by
      intro heq
      rw [Metric.mem_ball, dist_zero_right, heq, Complex.norm_real,
        Real.norm_of_nonneg r₀_pos.le] at hz
      exact lt_irrefl r₀ hz
    have hval : u z / (1 - u z) - B * (1 - z / (r₀ : ℂ))⁻¹ = H_W z := by
      have hg0 : g z ≠ 0 := g_ne_zero_on_closedBall z (Metric.ball_subset_closedBall hz)
      have hr0_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r₀_pos.ne'
      have hzsub : z - (r₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
      have h1zr : 1 - z / (r₀ : ℂ) = -(z - (r₀ : ℂ)) / (r₀ : ℂ) := by
        field_simp [hr0_ne]; ring
      dsimp [H_W]
      rw [dslope_of_ne _ hne, slope_def_field, ← mul_g_eq hne]
      dsimp [F_W, B]
      rw [h1zr]
      field_simp [hg0, hr0_ne, hzsub]
    rw [hval] at hsub
    refine hsub.congr_fun fun n => ?_
    rw [div_eq_mul_inv, mul_pow]
    ring
  have hlimC := coeff_mul_r₀_pow_tendsto_zero hR_gt hdiff_HW hsum_HW
  have hlimR : Tendsto (fun n : ℕ => W n * r₀ ^ n - B.re) atTop (nhds 0) := by
    have hre := (Complex.continuous_re.tendsto 0).comp hlimC
    simp only [Complex.zero_re] at hre
    refine hre.congr fun n => ?_
    have hr0_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r₀_pos.ne'
    have hpow : (r₀ : ℂ)⁻¹ ^ n * (r₀ : ℂ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hr0_ne, one_pow]
    have hsimp : ((W n : ℂ) - B * (r₀ : ℂ)⁻¹ ^ n) * (r₀ : ℂ) ^ n =
        ((W n * r₀ ^ n : ℝ) : ℂ) - B := by
      rw [sub_mul, mul_assoc, hpow, mul_one]
      push_cast; ring
    rw [Function.comp_apply, hsimp, Complex.sub_re, Complex.ofReal_re]
  have hlimW : Tendsto (fun n : ℕ => W n * r₀ ^ n) atTop (nhds B.re) := by
    simpa using hlimR.add_const B.re
  obtain ⟨M, hM⟩ := (Metric.isBounded_range_of_tendsto _ hlimW).subset_closedBall 0
  refine ⟨max M 1, by positivity, fun n => ?_⟩
  have hn_le : W n * r₀ ^ n ≤ max M 1 := by
    have hmem : W n * r₀ ^ n ∈ Metric.closedBall (0 : ℝ) M := hM ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact le_trans (le_abs_self _) (le_trans hmem (le_max_left M 1))
  have hrp : 0 < r₀ ^ n := pow_pos r₀_pos n
  calc W n = (W n * r₀ ^ n) * r₀⁻¹ ^ n := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ r₀_pos.ne', one_pow, mul_one]
    _ ≤ max M 1 * r₀⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right hn_le (pow_nonneg (inv_nonneg.mpr r₀_pos.le) n)

private lemma tendsto_D_div {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => D m n / ((n : ℝ) * r₀⁻¹ ^ n)) atTop
      (nhds (if Even m then 1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1) ^ 2) else 0)) := by
  by_cases hev : Even m
  · -- Even `m`: double pole at `r₀`
    rw [if_pos hev]
    let P : ℂ → ℂ := fun w => ∑ j ∈ Finset.range m, w ^ j
    have hP_mul : ∀ w : ℂ, (1 - w) * P w = 1 - w ^ m := by
      intro w
      dsimp [P]
      rw [mul_comm]
      exact geom_sum_mul_neg w m
    have hP_one : P 1 = (m : ℂ) := by simp [P]
    let den : ℂ → ℂ := fun z => g z * P (u z)
    have hdiff_den : DifferentiableOn ℂ den (Metric.ball 0 1) := by
      refine differentiableOn_g.mul ?_
      dsimp [P]
      exact DifferentiableOn.fun_sum fun j _ => differentiableOn_u.pow j
    have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, den z ≠ 0 := by
      intro z hz
      by_cases hzr : z = (r₀ : ℂ)
      · rw [hzr]
        dsimp [den]
        rw [g_r₀, u_r₀, hP_one]
        refine mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'))
          (Nat.cast_ne_zero.mpr (by omega))
      · intro h0
        have hmul : (z - (r₀ : ℂ)) * den z = 1 - u z ^ m := by
          dsimp [den]
          rw [← mul_assoc, mul_g_eq hzr, hP_mul]
        rw [h0, mul_zero] at hmul
        have hum : u z ^ m = 1 := by linear_combination hmul
        have hlt := norm_u_lt_one_of_ne_r₀ hz hzr
        have hpow_lt : ‖u z ^ m‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
        rw [hum, norm_one] at hpow_lt
        exact lt_irrefl 1 hpow_lt
    obtain ⟨R, hR_gt, hR_lt, hden_R⟩ :=
      exists_closedBall_ne_zero hdiff_den.continuousOn hden_ne
    have hR_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hz hR_lt
    let F_m : ℂ → ℂ := fun z => u z ^ m / (den z) ^ 2
    have hdiff_Fm : DifferentiableOn ℂ F_m (Metric.closedBall 0 R) :=
      ((differentiableOn_u.pow m).mono hR_sub).div ((hdiff_den.mono hR_sub).pow 2)
        (fun z hz => pow_ne_zero 2 (hden_R z hz))
    have hr0_nhds : Metric.closedBall (0 : ℂ) R ∈ nhds (r₀ : ℂ) := by
      refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_) Metric.ball_subset_closedBall
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg r₀_pos.le]
      exact hR_gt
    let F₁ : ℂ → ℂ := dslope F_m (r₀ : ℂ)
    have hdiff_F1 : DifferentiableOn ℂ F₁ (Metric.closedBall 0 R) :=
      (Complex.differentiableOn_dslope hr0_nhds).mpr hdiff_Fm
    let H_m : ℂ → ℂ := dslope F₁ (r₀ : ℂ)
    have hdiff_Hm : DifferentiableOn ℂ H_m (Metric.closedBall 0 R) :=
      (Complex.differentiableOn_dslope hr0_nhds).mpr hdiff_F1
    let A : ℂ := F_m (r₀ : ℂ) / (r₀ : ℂ) ^ 2
    let B : ℂ := -F₁ (r₀ : ℂ) / (r₀ : ℂ)
    have hA_val : A = ((1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1) ^ 2) : ℝ) : ℂ) := by
      dsimp [A, F_m, den]
      rw [u_r₀, one_pow, g_r₀, hP_one]
      have hr0C : (r₀ : ℂ) = ((Real.exp 1 - 1 : ℝ) : ℂ) / (Real.exp 1 : ℂ) := by
        exact_mod_cast r₀_eq_div
      rw [hr0C]
      have he : (Real.exp 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos 1).ne'
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he1 : ((Real.exp 1 - 1 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr exp_one_sub_one_pos.ne'
      push_cast
      field_simp [he, hmC, he1]
    have hsum_Hm : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
        HasSum (fun n : ℕ =>
          ((D m n : ℂ) - A * ((n + 1 : ℕ) : ℂ) * (r₀ : ℂ)⁻¹ ^ n - B * (r₀ : ℂ)⁻¹ ^ n) * z ^ n)
          (H_m z) := by
      intro z hz
      have hD := hasSum_D_mul_pow hm hz
      have hzr : ‖z / (r₀ : ℂ)‖ < 1 := by
        rw [Metric.mem_ball, dist_zero_right] at hz
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg r₀_pos.le, div_lt_one r₀_pos]
        exact hz
      have hA_sum := (hasSum_one_div_one_sub_sq hzr).mul_left A
      have hB_sum := (hasSum_geometric_of_norm_lt_one hzr).mul_left B
      have hsub := (hD.sub hA_sum).sub hB_sum
      have hne : z ≠ (r₀ : ℂ) := by
        intro heq
        rw [Metric.mem_ball, dist_zero_right, heq, Complex.norm_real,
          Real.norm_of_nonneg r₀_pos.le] at hz
        exact lt_irrefl r₀ hz
      have hval : G m z - A * (1 / (1 - z / (r₀ : ℂ)) ^ 2) - B * (1 - z / (r₀ : ℂ))⁻¹ = H_m z := by
        have hden0 : den z ≠ 0 := hden_ne z (Metric.ball_subset_closedBall hz)
        have hr0_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r₀_pos.ne'
        have hzsub : z - (r₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hne
        have h1um : 1 - u z ^ m = (z - (r₀ : ℂ)) * den z := by
          dsimp [den]
          rw [← mul_assoc, mul_g_eq hne, hP_mul]
        have h1zr : 1 - z / (r₀ : ℂ) = -(z - (r₀ : ℂ)) / (r₀ : ℂ) := by
          field_simp [hr0_ne]; ring
        have hGm : G m z = F_m z / (z - (r₀ : ℂ)) ^ 2 := by
          unfold G
          rw [if_pos hev, h1um]
          dsimp [F_m]
          field_simp [hden0, hzsub]
        have hFm_exp : F_m z = F_m (r₀ : ℂ) + F₁ (r₀ : ℂ) * (z - (r₀ : ℂ)) +
            (z - (r₀ : ℂ)) ^ 2 * H_m z := by
          have h1 : F_m z - F_m (r₀ : ℂ) = (z - (r₀ : ℂ)) * F₁ z := by
            dsimp [F₁]
            rw [dslope_of_ne _ hne, slope_def_field, mul_div_cancel₀ _ hzsub]
          have h2 : F₁ z - F₁ (r₀ : ℂ) = (z - (r₀ : ℂ)) * H_m z := by
            dsimp [H_m]
            rw [dslope_of_ne _ hne, slope_def_field, mul_div_cancel₀ _ hzsub]
          linear_combination h1 + (z - (r₀ : ℂ)) * h2
        rw [hGm, hFm_exp, h1zr]
        dsimp [A, B]
        field_simp [hr0_ne, hzsub]
        ring
      rw [hval] at hsub
      refine hsub.congr_fun fun n => ?_
      rw [div_eq_mul_inv, mul_pow]
      ring
    have hlimC := coeff_mul_r₀_pow_tendsto_zero hR_gt hdiff_Hm hsum_Hm
    have hlimR : Tendsto (fun n : ℕ =>
        D m n * r₀ ^ n - (1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1) ^ 2)) * ((n + 1 : ℕ) : ℝ) - B.re)
        atTop (nhds 0) := by
      have hre := (Complex.continuous_re.tendsto 0).comp hlimC
      simp only [Complex.zero_re] at hre
      refine hre.congr fun n => ?_
      have hr0_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r₀_pos.ne'
      have hpow : (r₀ : ℂ)⁻¹ ^ n * (r₀ : ℂ) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hr0_ne, one_pow]
      have hsimp : ((D m n : ℂ) - A * ((n + 1 : ℕ) : ℂ) * (r₀ : ℂ)⁻¹ ^ n -
          B * (r₀ : ℂ)⁻¹ ^ n) * (r₀ : ℂ) ^ n =
          ((D m n * r₀ ^ n : ℝ) : ℂ) - A * ((n + 1 : ℕ) : ℂ) - B := by
        calc ((D m n : ℂ) - A * ((n + 1 : ℕ) : ℂ) * (r₀ : ℂ)⁻¹ ^ n -
              B * (r₀ : ℂ)⁻¹ ^ n) * (r₀ : ℂ) ^ n
            = (D m n : ℂ) * (r₀ : ℂ) ^ n - A * ((n + 1 : ℕ) : ℂ) * ((r₀ : ℂ)⁻¹ ^ n * (r₀ : ℂ) ^ n) -
                B * ((r₀ : ℂ)⁻¹ ^ n * (r₀ : ℂ) ^ n) := by ring
          _ = ((D m n * r₀ ^ n : ℝ) : ℂ) - A * ((n + 1 : ℕ) : ℂ) - B := by
                rw [hpow, mul_one, mul_one]; push_cast; ring
      rw [Function.comp_apply, hsimp, hA_val, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    let L : ℝ := 1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1) ^ 2)
    have hdiv_zero : Tendsto (fun n : ℕ =>
        (D m n * r₀ ^ n - L * ((n + 1 : ℕ) : ℝ) - B.re) / (n : ℝ)) atTop (nhds 0) :=
      hlimR.div_atTop tendsto_natCast_atTop_atTop
    have hinv_zero : Tendsto (fun n : ℕ => (L + B.re) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsum_lim : Tendsto (fun n : ℕ =>
        (D m n * r₀ ^ n - L * ((n + 1 : ℕ) : ℝ) - B.re) / (n : ℝ) +
          (L + B.re) / (n : ℝ) + L) atTop (nhds L) := by
      simpa using (hdiv_zero.add hinv_zero).add_const L
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrp : r₀ ^ n ≠ 0 := pow_ne_zero n r₀_pos.ne'
    have hinv : r₀⁻¹ ^ n = (r₀ ^ n)⁻¹ := inv_pow r₀ n
    rw [hinv]
    push_cast
    field_simp [hnr, hrp]
    ring
  · -- Odd `m`: `1 + u(z)^m ≠ 0` on `closedBall 0 r₀`, so `G m` is holomorphic past `r₀`
    rw [if_neg hev]
    have hden_ne : ∀ z ∈ Metric.closedBall (0 : ℂ) r₀, 1 + u z ^ m ≠ 0 := by
      intro z hz
      by_cases hzr : z = (r₀ : ℂ)
      · rw [hzr, u_r₀, one_pow]; norm_num
      · intro h0
        have hum : u z ^ m = -1 := by linear_combination h0
        have hlt := norm_u_lt_one_of_ne_r₀ hz hzr
        have hpow_lt : ‖u z ^ m‖ < 1 := by
          rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
        rw [hum, norm_neg, norm_one] at hpow_lt
        exact lt_irrefl 1 hpow_lt
    have hcont_den : ContinuousOn (fun z : ℂ => 1 + u z ^ m) (Metric.ball 0 1) :=
      ((differentiableOn_const 1).add (differentiableOn_u.pow m)).continuousOn
    obtain ⟨R, hR_gt, hR_lt, hden_R⟩ := exists_closedBall_ne_zero hcont_den hden_ne
    have hR_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball 0 1 := fun z hz => by
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_ball, dist_zero_right]
      exact lt_of_le_of_lt hz hR_lt
    have hdiff_Gm : DifferentiableOn ℂ (G m) (Metric.closedBall 0 R) := by
      have hEq : G m = fun z => -u z ^ m / (1 + u z ^ m) ^ 2 := by
        ext z; simp [G, hev]
      rw [hEq]
      exact ((differentiableOn_u.pow m).neg.mono hR_sub).div
        (((differentiableOn_const 1).add (differentiableOn_u.pow m)).mono hR_sub |>.pow 2)
        (fun z hz => pow_ne_zero 2 (hden_R z hz))
    have hlimC := coeff_mul_r₀_pow_tendsto_zero hR_gt hdiff_Gm
      (fun z hz => hasSum_D_mul_pow hm hz)
    have hlimR : Tendsto (fun n : ℕ => D m n * r₀ ^ n) atTop (nhds 0) := by
      have hre := (Complex.continuous_re.tendsto 0).comp hlimC
      simp only [Complex.zero_re] at hre
      refine hre.congr fun n => ?_
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    have hdiv : Tendsto (fun n : ℕ => (D m n * r₀ ^ n) / (n : ℝ)) atTop (nhds 0) := by
      simpa using hlimR.div_atTop tendsto_natCast_atTop_atTop
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrp : r₀ ^ n ≠ 0 := pow_ne_zero n r₀_pos.ne'
    rw [inv_pow]
    field_simp [hnr, hrp]

/-! ### Section 6: 5-line tail bound and `(riemannZeta 3).re / 8` sum -/

private lemma abs_D_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    |D m n| ≤ ((n : ℝ) / (m : ℝ)) * W n := by
  unfold D
  calc |∑ j ∈ Finset.Icc 1 (n / m), (-1 : ℝ) ^ (j * m) * (j : ℝ) * w n (j * m)|
      ≤ ∑ j ∈ Finset.Icc 1 (n / m), |(-1 : ℝ) ^ (j * m) * (j : ℝ) * w n (j * m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.Icc 1 (n / m), (j : ℝ) * w n (j * m) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg j), abs_of_nonneg (w_nonneg n (j * m))]
    _ ≤ ∑ j ∈ Finset.Icc 1 (n / m), ((n : ℝ) / (m : ℝ)) * w n (j * m) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjm : j * m ≤ n := by
          calc j * m ≤ (n / m) * m := Nat.mul_le_mul_right m (Finset.mem_Icc.mp hj).2
            _ ≤ n := Nat.div_mul_le_self n m
        have hj_le : (j : ℝ) ≤ (n : ℝ) / (m : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
          exact_mod_cast hjm
        exact mul_le_mul_of_nonneg_right hj_le (w_nonneg n (j * m))
    _ = ((n : ℝ) / (m : ℝ)) * ∑ j ∈ Finset.Icc 1 (n / m), w n (j * m) := by
        rw [Finset.mul_sum]
    _ ≤ ((n : ℝ) / (m : ℝ)) * W n := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold W
        have hinj : ∀ j₁ ∈ Finset.Icc 1 (n / m), ∀ j₂ ∈ Finset.Icc 1 (n / m),
            j₁ * m = j₂ * m → j₁ = j₂ := fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hm h
        have hsub : (Finset.Icc 1 (n / m)).image (fun j => j * m) ⊆ Finset.Icc 1 n := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
          simp only [Finset.mem_Icc] at hj ⊢
          exact ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
            le_trans (Nat.mul_le_mul_right m hj.2) (Nat.div_mul_le_self n m)⟩
        calc ∑ j ∈ Finset.Icc 1 (n / m), w n (j * m)
            = ∑ k ∈ (Finset.Icc 1 (n / m)).image (fun j => j * m), w n k :=
              (Finset.sum_image hinj).symm
          _ ≤ ∑ k ∈ Finset.Icc 1 n, w n k :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => w_nonneg n _)

private lemma sum_inv_sq_tail_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    ∑ m ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty (by omega : ¬ M + 1 ≤ 0), Finset.sum_empty]
    positivity
  | succ k ih =>
    by_cases hk : k + 1 < M + 1
    · simp only [Finset.Icc_eq_empty (by omega : ¬ M + 1 ≤ k + 1), Finset.sum_empty]
      positivity
    · push Not at hk
      -- Stronger telescoping bound: `≤ 1/M - 1/(k+1)`!
      suffices htel : ∀ N : ℕ, M ≤ N →
          ∑ m ∈ Finset.Icc (M + 1) N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / (N : ℝ) by
        have h := htel (k + 1) (by omega)
        have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        linarith
      intro N hMN
      induction N with
      | zero => omega
      | succ r ihr =>
        by_cases hMr : M = r + 1
        · subst hMr
          simp
        · have hMr' : M ≤ r := by omega
          have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
          have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsplit : Finset.Icc (M + 1) (r + 1) =
              insert (r + 1) (Finset.Icc (M + 1) r) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ hr_pos.ne' hr1_pos.ne', one_mul, mul_one]
            push_cast
            have hnum : (r : ℝ) + 1 - (r : ℝ) = 1 := by ring
            rw [hnum]
            refine one_div_le_one_div_of_le (by positivity) ?_
            nlinarith
          linarith [ihr hMr']

private lemma abs_tail_sum_le {M : ℕ} (hM : 1 ≤ M) (n : ℕ) :
    |∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n| ≤
      (1 / (M : ℝ)) * (n : ℝ) * W n := by
  calc |∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n|
      ≤ ∑ m ∈ Finset.Icc (M + 1) n, |(1 / (m : ℝ)) * D m n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.Icc (M + 1) n, ((1 : ℝ) / (m : ℝ) ^ 2) * ((n : ℝ) * W n) := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
        have hD := abs_D_le hm1 n
        calc (1 / (m : ℝ)) * |D m n|
            ≤ (1 / (m : ℝ)) * (((n : ℝ) / (m : ℝ)) * W n) :=
              mul_le_mul_of_nonneg_left hD (by positivity)
          _ = ((1 : ℝ) / (m : ℝ) ^ 2) * ((n : ℝ) * W n) := by ring
    _ = (∑ m ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (m : ℝ) ^ 2) * ((n : ℝ) * W n) := by
        rw [← Finset.sum_mul]
    _ ≤ (1 / (M : ℝ)) * ((n : ℝ) * W n) :=
        mul_le_mul_of_nonneg_right (sum_inv_sq_tail_le hM n) (mul_nonneg (Nat.cast_nonneg n) (W_nonneg n))
    _ = (1 / (M : ℝ)) * (n : ℝ) * W n := by ring

private lemma riemannZeta_three_re_eq :
    (riemannZeta 3).re = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 := by
  have hz := zeta_eq_tsum_one_div_nat_cpow (s := (3 : ℂ)) (by norm_num)
  rw [hz]
  have hterm : ∀ n : ℕ, (1 : ℂ) / (n : ℂ) ^ (3 : ℂ) = (((1 : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    intro n
    have : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
    rw [this, Complex.cpow_natCast]
    push_cast; rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

private lemma riemannZeta_three_re_pos : 0 < (riemannZeta 3).re := by
  rw [riemannZeta_three_re_eq]
  have hsumm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
    simp [one_div]
  have hle : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 3 ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 3 :=
    hsumm.le_tsum 1 (fun n _ => by positivity)
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ 3 = 1 := by norm_num
  linarith

private lemma tendsto_even_inv_cube :
    Tendsto (fun M : ℕ => ∑ m ∈ Finset.Icc 1 M, if Even m then (1 : ℝ) / (m : ℝ) ^ 3 else 0)
      atTop (nhds ((riemannZeta 3).re / 8)) := by
  have hsumm_all : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 3) := by
    simp [one_div]
  let f : ℕ → ℝ := fun m => if Even m then (1 : ℝ) / (m : ℝ) ^ 3 else 0
  have hsumm_f : Summable f := by
    refine Summable.of_nonneg_of_le (fun m => by dsimp [f]; split_ifs <;> positivity)
      (fun m => by dsimp [f]; split_ifs <;> [exact le_rfl; positivity]) hsumm_all
  have htsum_f : ∑' m : ℕ, f m = (riemannZeta 3).re / 8 := by
    rw [riemannZeta_three_re_eq]
    have hhalf : HasSum (fun j : ℕ => (1 : ℝ) / ((2 * j : ℕ) : ℝ) ^ 3)
        ((∑' j : ℕ, (1 : ℝ) / (j : ℝ) ^ 3) / 8) := by
      have h := hsumm_all.hasSum.div_const (8 : ℝ)
      refine h.congr_fun fun j => ?_
      push_cast
      ring
    have hinj : Function.Injective (fun j : ℕ => 2 * j) := fun _ _ h => by dsimp at h; omega
    have hcomp := (Function.Injective.hasSum_iff hinj (f := f) (by
      intro m hm
      dsimp [f]
      rw [if_neg]
      intro hev
      rcases hev with ⟨j, rfl⟩
      exact hm ⟨j, by dsimp; omega⟩)).mp (by
        refine hhalf.congr_fun fun j => ?_
        dsimp [f]
        rw [if_pos ⟨j, by omega⟩])
    exact hcomp.tsum_eq
  have ht := hsumm_f.hasSum.tendsto_sum_nat
  rw [htsum_f] at ht
  have hshift := ht.comp (tendsto_add_atTop_nat 1)
  refine hshift.congr fun M => ?_
  dsimp [Function.comp_apply, f]
  have hsplit : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp

/-! ### Section 7: Final assembly -/

private lemma main_limit :
    Tendsto (fun n : ℕ =>
        ((-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ)) / ((n : ℝ) * r₀⁻¹ ^ n))
      atTop (nhds ((riemannZeta 3).re / (8 * (Real.exp 1 - 1) ^ 2))) := by
  obtain ⟨C, hC_pos, hW_le⟩ := exists_W_le
  rw [Metric.tendsto_atTop]
  intro ε hε
  let L : ℝ := (riemannZeta 3).re / (8 * (Real.exp 1 - 1) ^ 2)
  have hL_lim : Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.Icc 1 M,
        (1 / (m : ℝ)) * (if Even m then 1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1) ^ 2) else 0))
      atTop (nhds L) := by
    have h := tendsto_even_inv_cube.div_const ((Real.exp 1 - 1) ^ 2)
    have hL_eq : (riemannZeta 3).re / 8 / (Real.exp 1 - 1) ^ 2 = L := by
      dsimp [L]; rw [div_div]
    rw [hL_eq] at h
    refine h.congr fun M => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · simp only [div_eq_mul_inv, mul_inv]; ring
    · simp
  rw [Metric.tendsto_atTop] at hL_lim
  obtain ⟨M₁, hM₁⟩ := hL_lim (ε / 3) (by linarith)
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (3 * C / ε)
  let M : ℕ := max (max M₁ M₂) 1
  have hM_ge1 : 1 ≤ M := le_max_right _ _
  have hM_geM1 : M₁ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_gt : 3 * C / ε < (M : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast le_trans (le_max_right _ _) (le_max_left _ _))
  have hCM : C / (M : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM_ge1)]
    have : 3 * C < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
    linarith
  let S_M : ℝ := ∑ m ∈ Finset.Icc 1 M,
    (1 / (m : ℝ)) * (if Even m then 1 / ((m : ℝ) ^ 2 * (Real.exp 1 - 1) ^ 2) else 0)
  have hSM_close : |S_M - L| < ε / 3 := by
    rw [← Real.dist_eq]
    exact hM₁ M hM_geM1
  have hhead_lim : Tendsto
      (fun n : ℕ => ∑ m ∈ Finset.Icc 1 M,
        (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n)))
      atTop (nhds S_M) := by
    refine tendsto_finsetSum _ fun m hm => ?_
    exact (tendsto_D_div (Finset.mem_Icc.mp hm).1).const_mul (1 / (m : ℝ))
  rw [Metric.tendsto_atTop] at hhead_lim
  obtain ⟨N₁, hN₁⟩ := hhead_lim (ε / 3) (by linarith)
  refine ⟨max N₁ M, fun n hn => ?_⟩
  have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_M : M ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := le_trans hM_ge1 hn_M
  have hdenom_pos : 0 < (n : ℝ) * r₀⁻¹ ^ n :=
    mul_pos (Nat.cast_pos.mpr hn1) (pow_pos (inv_pos.mpr r₀_pos) n)
  -- Split `a_eq_sum_D` into `m ∈ Icc 1 M` and `m ∈ Icc (M+1) n`
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Icc (M + 1) n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have ha_split : ((-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ)) / ((n : ℝ) * r₀⁻¹ ^ n) =
      (∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) +
      (∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n) / ((n : ℝ) * r₀⁻¹ ^ n) := by
    rw [a_eq_sum_D, hsplit, Finset.sum_union hdisj, add_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [Real.dist_eq, ha_split]
  have hhead_close : |(∑ m ∈ Finset.Icc 1 M,
      (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) - S_M| < ε / 3 := by
    simpa [Real.dist_eq] using hN₁ n hn_N1
  have htail_close : |(∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n) /
      ((n : ℝ) * r₀⁻¹ ^ n)| < ε / 3 := by
    rw [abs_div, abs_of_pos hdenom_pos, div_lt_iff₀ hdenom_pos]
    calc |∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n|
        ≤ (1 / (M : ℝ)) * (n : ℝ) * W n := abs_tail_sum_le hM_ge1 n
      _ ≤ (1 / (M : ℝ)) * (n : ℝ) * (C * r₀⁻¹ ^ n) :=
          mul_le_mul_of_nonneg_left (hW_le n) (by positivity)
      _ = (C / (M : ℝ)) * ((n : ℝ) * r₀⁻¹ ^ n) := by ring
      _ < (ε / 3) * ((n : ℝ) * r₀⁻¹ ^ n) :=
          mul_lt_mul_of_pos_right hCM hdenom_pos
  have htri : |(∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) +
      (∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n) / ((n : ℝ) * r₀⁻¹ ^ n) - L| ≤
      |(∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) - S_M| +
      |S_M - L| +
      |(∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n) / ((n : ℝ) * r₀⁻¹ ^ n)| := by
    have h1 := abs_add_le
      ((∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) - L)
      ((∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n) / ((n : ℝ) * r₀⁻¹ ^ n))
    have h2 := abs_add_le
      ((∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) - S_M)
      (S_M - L)
    have heq1 : (∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) +
        (∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n) / ((n : ℝ) * r₀⁻¹ ^ n) - L =
        ((∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) - L) +
        (∑ m ∈ Finset.Icc (M + 1) n, (1 / (m : ℝ)) * D m n) / ((n : ℝ) * r₀⁻¹ ^ n) := by ring
    have heq2 : (∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) - L =
        ((∑ m ∈ Finset.Icc 1 M, (1 / (m : ℝ)) * (D m n / ((n : ℝ) * r₀⁻¹ ^ n))) - S_M) +
        (S_M - L) := by ring
    rw [heq1, heq2]; rw [heq2] at h1; linarith
  linarith

private lemma main_proof :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n.factorial : ℝ) * (-1) ^ n * (riemannZeta 3).re * n * Real.exp n
        / (8 * (Real.exp 1 - 1) ^ (n + 2))) := by
  let L : ℝ := (riemannZeta 3).re / (8 * (Real.exp 1 - 1) ^ 2)
  have hL_pos : 0 < L :=
    div_pos riemannZeta_three_re_pos (mul_pos (by norm_num) (pow_pos exp_one_sub_one_pos 2))
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto
        (fun n : ℕ =>
          (((-1 : ℝ) ^ n * (a n : ℝ) / (n.factorial : ℝ)) / ((n : ℝ) * r₀⁻¹ ^ n)) / L)
        atTop (nhds (L / L)) := main_limit.div_const L
    rw [div_self hL_pos.ne'] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz3 : (riemannZeta 3).re ≠ 0 := riemannZeta_three_re_pos.ne'
    have he1 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    have hexpn : Real.exp n = (Real.exp 1) ^ n := by
      rw [← Real.exp_nat_mul, mul_one]
    have hr0_inv_pow : r₀⁻¹ ^ n = Real.exp n / (Real.exp 1 - 1) ^ n := by
      rw [r₀_eq_div, inv_div, div_pow, hexpn]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
      rw [← mul_pow]; norm_num
    have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hpow2 : (Real.exp 1 - 1) ^ (n + 2) = (Real.exp 1 - 1) ^ n * (Real.exp 1 - 1) ^ 2 :=
      pow_add _ n 2
    have hrhs_eq : (n.factorial : ℝ) * (-1) ^ n * (riemannZeta 3).re * n * Real.exp n /
        (8 * (Real.exp 1 - 1) ^ (n + 2)) =
        (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((n : ℝ) * r₀⁻¹ ^ n) * L := by
      dsimp [L]
      rw [hr0_inv_pow, hpow2]
      have hpow_ne : (Real.exp 1 - 1) ^ n ≠ 0 := pow_ne_zero n he1
      field_simp [he1, hpow_ne]
    rw [Pi.div_apply, hrhs_eq, div_div, div_div]
    have hr0_pow_ne : r₀⁻¹ ^ n ≠ 0 := pow_ne_zero n (inv_ne_zero r₀_pos.ne')
    have hden1 : (n.factorial : ℝ) * ((n : ℝ) * r₀⁻¹ ^ n * L) ≠ 0 :=
      mul_ne_zero hnf (mul_ne_zero (mul_ne_zero hnr hr0_pow_ne) hL_pos.ne')
    have hden2 : (-1 : ℝ) ^ n * (n.factorial : ℝ) * ((n : ℝ) * r₀⁻¹ ^ n) * L ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hsign_ne hnf) (mul_ne_zero hnr hr0_pow_ne)) hL_pos.ne'
    rw [div_eq_div_iff hden1 hden2]
    linear_combination (a n : ℝ) * (n.factorial : ℝ) * ((n : ℝ) * r₀⁻¹ ^ n) * L * hsign
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hz3 : (riemannZeta 3).re ≠ 0 := riemannZeta_three_re_pos.ne'
    have he1 : Real.exp 1 - 1 ≠ 0 := exp_one_sub_one_pos.ne'
    have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hexpn_ne : Real.exp n ≠ 0 := (Real.exp_pos n).ne'
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hnf hsign_ne) hz3) hnr) hexpn_ne)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ he1))

end OEIS_A330450_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a330450.main :=
  OEIS_A330450_Proof.main_proof
