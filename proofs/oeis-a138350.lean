import OMAStatements.S_oeis_a138350

/-!
# Proof of OEIS A138350 e.g.f.

For any real `x ≠ 0`, dominated convergence moves the exponential series inside the
double integral defining `a n`, factoring the integrand into a finite combination of
1D integrals. The cross term vanishes by `t ↦ π - t` symmetry, while `t ↦ 2 * t`
and integration by parts reduce the remaining 1D integrals to `(1/π) ∫_0^π exp(2x cos θ) dθ`
and `(1/π) ∫_0^π exp(2x cos θ) cos θ dθ`, which match `I0 (2 * x)` and `I1 (2 * x)`
term by term via Wallis's cosine-power formula.
-/

namespace OMA.P_oeis_a138350

open OMA.S_oeis_a138350 Real MeasureTheory intervalIntegral

private lemma real_hasSum_exp (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

private lemma real_summable_exp (x : ℝ) :
    Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
  (real_hasSum_exp x).summable

private lemma integral_cos_pow_odd (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * k + 1) = 0 := by
  have h : ∫ θ in (0 : ℝ)..π, Real.cos (π - θ) ^ (2 * k + 1) =
      ∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * k + 1) := by
    simpa [sub_zero, sub_self] using
      (intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
        (fun θ => Real.cos θ ^ (2 * k + 1)) π)
  have hneg : ∫ θ in (0 : ℝ)..π, Real.cos (π - θ) ^ (2 * k + 1) =
      - ∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * k + 1) := by
    have hfun : (fun θ => Real.cos (π - θ) ^ (2 * k + 1)) =
        fun θ => - (Real.cos θ ^ (2 * k + 1)) := by
      funext θ
      rw [Real.cos_pi_sub, neg_pow, Odd.neg_one_pow ⟨k, rfl⟩, neg_one_mul]
    rw [hfun, intervalIntegral.integral_neg]
  linarith

private lemma integral_cos_pow_even (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos θ ^ (2 * k) =
      π * ((2 * k).factorial : ℝ) / ((4 : ℝ) ^ k * ((k.factorial : ℝ) ^ 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := @integral_cos_pow 0 π (2 * k)
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, hstep]
    simp only [Real.sin_pi, mul_zero, Real.sin_zero, sub_zero, zero_div, zero_add]
    rw [ih]
    have hf1 : ((2 * k + 2).factorial : ℝ) =
        ((2 : ℝ) * k + 2) * ((2 : ℝ) * k + 1) * ((2 * k).factorial : ℝ) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hf2 : (((k + 1).factorial : ℝ)) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hf1, hf2, pow_succ]
    have hne1 : (4 : ℝ) ^ k ≠ 0 := by positivity
    have hne2 : (k.factorial : ℝ) ≠ 0 := by positivity
    have hne3 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hne4 : (2 : ℝ) * k + 2 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma hasSum_bessel_I0 (w : ℝ) :
    HasSum (fun k : ℕ => (w / 2) ^ (2 * k) / ((k.factorial : ℝ) ^ 2))
      ((1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ)) := by
  let F : ℕ → ℝ → ℝ := fun m θ => (1 / π) * (w ^ m / (m.factorial : ℝ) * Real.cos θ ^ m)
  let b : ℕ → ℝ := fun m => (1 / π) * (|w| ^ m / (m.factorial : ℝ))
  have hswap : HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..π, F m θ)
      (∫ θ in (0 : ℝ)..π, (1 / π) * Real.exp (w * Real.cos θ)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => b m)
    · intro m
      exact ((continuous_const.mul (continuous_const.mul (Real.continuous_cos.pow m))).aestronglyMeasurable)
    · intro m
      filter_upwards with θ _
      simp only [F, b, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
        abs_one, abs_of_pos Real.pi_pos]
      have hcos : |Real.cos θ| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      gcongr
      simpa using mul_le_of_le_one_right (by positivity) hcos
    · filter_upwards with θ _
      simpa [b] using (real_summable_exp |w|).mul_left (1 / π)
    · exact intervalIntegrable_const
    · filter_upwards with θ _
      have h0 : HasSum (fun m : ℕ => (w * Real.cos θ) ^ m / (m.factorial : ℝ))
          (Real.exp (w * Real.cos θ)) := real_hasSum_exp (w * Real.cos θ)
      have h1 : (fun m : ℕ => F m θ) =
          fun m : ℕ => (1 / π) * ((w * Real.cos θ) ^ m / (m.factorial : ℝ)) := by
        funext m
        simp only [F, mul_pow]
        ring
      rw [h1]
      exact h0.mul_left (1 / π)
  have hterm : ∀ m : ℕ, ∫ θ in (0 : ℝ)..π, F m θ =
      if m % 2 = 0 then (w / 2) ^ m / (((m / 2).factorial : ℝ) ^ 2) else 0 := by
    intro m
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : m = 2 * k := by omega
      subst hk2
      have hev : (2 * k) % 2 = 0 := by omega
      rw [if_pos hev, integral_cos_pow_even k, show 2 * k / 2 = k by omega]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hf1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : (k.factorial : ℝ) ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h4, div_pow]
      field_simp
    · subst hk
      have hod : (2 * k + 1) % 2 ≠ 0 := by omega
      rw [if_neg hod, integral_cos_pow_odd k, mul_zero, mul_zero]
  simp_rw [hterm] at hswap
  have heq : (∫ θ in (0 : ℝ)..π, 1 / π * Real.exp (w * Real.cos θ)) =
      (1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) :=
    intervalIntegral.integral_const_mul _ _
  rw [heq] at hswap
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun k₁ k₂ h => by
    dsimp at h
    omega
  have hres : HasSum ((fun m : ℕ =>
      if m % 2 = 0 then (w / 2) ^ m / (((m / 2).factorial : ℝ) ^ 2) else 0) ∘
      (fun k : ℕ => 2 * k))
      ((1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ)) := by
    rw [hinj.hasSum_iff]
    · exact hswap
    · intro m hm
      have hod : m % 2 ≠ 0 := by
        intro hev
        apply hm
        refine ⟨m / 2, ?_⟩
        dsimp
        omega
      simp [hod]
  refine hres.congr_fun fun k => ?_
  dsimp
  simp [show 2 * k / 2 = k by omega]

private lemma eq_I0 (w : ℝ) :
    (1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) = I0 w :=
  (hasSum_bessel_I0 w).tsum_eq.symm

private lemma hasSum_bessel_I1 (w : ℝ) :
    HasSum (fun k : ℕ => (w / 2) ^ (2 * k + 1) / ((k.factorial : ℝ) * ((k + 1).factorial : ℝ)))
      ((1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ) := by
  let F : ℕ → ℝ → ℝ := fun m θ => (1 / π) * (w ^ m / (m.factorial : ℝ) * Real.cos θ ^ (m + 1))
  let b : ℕ → ℝ := fun m => (1 / π) * (|w| ^ m / (m.factorial : ℝ))
  have hswap : HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..π, F m θ)
      (∫ θ in (0 : ℝ)..π, (1 / π) * (Real.exp (w * Real.cos θ) * Real.cos θ)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun m _ => b m)
    · intro m
      exact ((continuous_const.mul (continuous_const.mul (Real.continuous_cos.pow (m + 1)))).aestronglyMeasurable)
    · intro m
      filter_upwards with θ _
      simp only [F, b, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast,
        abs_one, abs_of_pos Real.pi_pos]
      have hcos : |Real.cos θ| ^ (m + 1) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one θ)
      gcongr
      simpa using mul_le_of_le_one_right (by positivity) hcos
    · filter_upwards with θ _
      simpa [b] using (real_summable_exp |w|).mul_left (1 / π)
    · exact intervalIntegrable_const
    · filter_upwards with θ _
      have h0 : HasSum (fun m : ℕ => (w * Real.cos θ) ^ m / (m.factorial : ℝ))
          (Real.exp (w * Real.cos θ)) := real_hasSum_exp (w * Real.cos θ)
      have h1 : (fun m : ℕ => F m θ) =
          fun m : ℕ => (1 / π * Real.cos θ) * ((w * Real.cos θ) ^ m / (m.factorial : ℝ)) := by
        funext m
        simp only [F, mul_pow, pow_succ]
        ring
      rw [h1, show (1 / π) * (Real.exp (w * Real.cos θ) * Real.cos θ) =
          (1 / π * Real.cos θ) * Real.exp (w * Real.cos θ) by ring]
      exact h0.mul_left (1 / π * Real.cos θ)
  have hterm : ∀ m : ℕ, ∫ θ in (0 : ℝ)..π, F m θ =
      if m % 2 = 1 then
        (w / 2) ^ m / ((((m / 2).factorial : ℝ) * (((m / 2 + 1).factorial : ℝ))))
      else 0 := by
    intro m
    dsimp [F]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk2 : m = 2 * k := by omega
      subst hk2
      have hev : (2 * k) % 2 ≠ 1 := by omega
      rw [if_neg hev, integral_cos_pow_odd k, mul_zero, mul_zero]
    · subst hk
      have hod : (2 * k + 1) % 2 = 1 := by omega
      rw [if_pos hod, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        integral_cos_pow_even (k + 1), show (2 * k + 1) / 2 = k by omega]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hf1 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
      have hf2 : (k.factorial : ℝ) ≠ 0 := by positivity
      have hf3 : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      have hfac1 : ((2 * (k + 1)).factorial : ℝ) =
          (2 * ((k : ℝ) + 1)) * ((2 * k + 1).factorial : ℝ) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
        push_cast
        ring
      have hfac2 : (((k + 1).factorial : ℝ)) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have h4 : (4 : ℝ) ^ (k + 1) = (2 : ℝ) * (2 : ℝ) ^ (2 * k + 1) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (k + 1) = 1 + (2 * k + 1) by omega,
          pow_add, pow_one]
      rw [hfac1, h4, div_pow]
      field_simp
      rw [hfac2]
      ring
  simp_rw [hterm] at hswap
  have heq : (∫ θ in (0 : ℝ)..π, 1 / π * (Real.exp (w * Real.cos θ) * Real.cos θ)) =
      (1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ :=
    intervalIntegral.integral_const_mul _ _
  rw [heq] at hswap
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun k₁ k₂ h => by
    dsimp at h
    omega
  have hres : HasSum ((fun m : ℕ =>
      if m % 2 = 1 then
        (w / 2) ^ m / ((((m / 2).factorial : ℝ) * (((m / 2 + 1).factorial : ℝ))))
      else 0) ∘ (fun k : ℕ => 2 * k + 1))
      ((1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ) := by
    rw [hinj.hasSum_iff]
    · exact hswap
    · intro m hm
      have hev : m % 2 ≠ 1 := by
        intro hod
        apply hm
        refine ⟨m / 2, ?_⟩
        dsimp
        omega
      simp [hev]
  refine hres.congr_fun fun k => ?_
  dsimp
  simp [show (2 * k + 1) / 2 = k by omega]

private lemma eq_I1 (w : ℝ) :
    (1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ = I1 w :=
  (hasSum_bessel_I1 w).tsum_eq.symm

private lemma integral_two_mul_cos (h : ℝ → ℝ) (hc : Continuous h) :
    ∫ t in (0 : ℝ)..π, h (Real.cos (2 * t)) = ∫ θ in (0 : ℝ)..π, h (Real.cos θ) := by
  have hm := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := π) (c := (2 : ℝ))
    (fun θ => h (Real.cos θ)) (by norm_num)
  simp only [mul_zero, smul_eq_mul] at hm
  rw [hm]
  have hint1 : IntervalIntegrable (fun θ => h (Real.cos θ)) volume 0 π :=
    (hc.comp Real.continuous_cos).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ => h (Real.cos θ)) volume π (2 * π) :=
    (hc.comp Real.continuous_cos).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hsub : ∫ θ in π..(2 * π), h (Real.cos θ) = ∫ θ in (0 : ℝ)..π, h (Real.cos θ) := by
    have h0 := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := π)
      (fun θ => h (Real.cos θ)) (2 * π)
    simp only [sub_zero, show 2 * π - π = π by ring] at h0
    rw [← h0]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [Real.cos_two_pi_sub]
  rw [hsub]
  ring

private lemma integral_sin_sq_exp (w : ℝ) (hw : w ≠ 0) :
    ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.sin θ ^ 2 =
      (1 / w) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ := by
  let u : ℝ → ℝ := Real.sin
  let u' : ℝ → ℝ := Real.cos
  let v : ℝ → ℝ := fun θ => -Real.exp (w * Real.cos θ) / w
  let v' : ℝ → ℝ := fun θ => Real.exp (w * Real.cos θ) * Real.sin θ
  have hu : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt u (u' θ) θ := fun θ _ => Real.hasDerivAt_sin θ
  have hv : ∀ θ ∈ Set.uIcc (0 : ℝ) π, HasDerivAt v (v' θ) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t => w * Real.cos t) (w * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul w
    have h2 : HasDerivAt (fun t => Real.exp (w * Real.cos t))
        (Real.exp (w * Real.cos θ) * (w * (-Real.sin θ))) θ :=
      (Real.hasDerivAt_exp _).comp θ h1
    have h3 : HasDerivAt (fun t => -Real.exp (w * Real.cos t) / w)
        (-(Real.exp (w * Real.cos θ) * (w * (-Real.sin θ))) / w) θ :=
      (h2.neg).div_const w
    convert h3 using 1
    dsimp [v']
    field_simp
  have hiu : IntervalIntegrable u' volume 0 π := Real.continuous_cos.intervalIntegrable _ _
  have hiv : IntervalIntegrable v' volume 0 π :=
    ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).mul
      Real.continuous_sin).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hiu hiv
  have hlhs : ∫ θ in (0 : ℝ)..π, u θ * v' θ =
      ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.sin θ ^ 2 := by
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp [u, v']
    ring
  have hrhs : ∫ θ in (0 : ℝ)..π, u' θ * v θ =
      -(1 / w) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ := by
    have hfn : (fun θ => u' θ * v θ) =
        fun θ => -(1 / w) * (Real.exp (w * Real.cos θ) * Real.cos θ) := by
      funext θ
      dsimp [u', v]
      ring
    rw [hfn, intervalIntegral.integral_const_mul]
  rw [hlhs, hrhs] at hibp
  have hzero : u π * v π - u 0 * v 0 = 0 := by
    simp [u]
  rw [hzero, zero_sub, neg_mul, neg_neg] at hibp
  simp at hibp ⊢
  exact hibp

private lemma integral_cos_exp_odd (w : ℝ) :
    ∫ t in (0 : ℝ)..π, Real.exp (w * Real.cos (2 * t)) * Real.cos t * (2 / π * Real.sin t ^ 2) = 0 := by
  let f : ℝ → ℝ := fun t => Real.exp (w * Real.cos (2 * t)) * Real.cos t * (2 / π * Real.sin t ^ 2)
  change ∫ t in (0 : ℝ)..π, f t = 0
  have hsub : ∫ t in (0 : ℝ)..π, f (π - t) = ∫ t in (0 : ℝ)..π, f t := by
    simp [intervalIntegral.integral_comp_sub_left f π]
  have hneg : ∫ t in (0 : ℝ)..π, f (π - t) = - ∫ t in (0 : ℝ)..π, f t := by
    have hfun : (fun t => f (π - t)) = fun t => - f t := by
      funext t
      dsimp [f]
      rw [show 2 * (π - t) = 2 * π - 2 * t by ring, Real.cos_two_pi_sub,
        Real.cos_pi_sub, Real.sin_pi_sub]
      ring
    rw [hfun, intervalIntegral.integral_neg]
  linarith

private lemma double_integral_hasSum (z : ℝ) :
    HasSum (fun n : ℕ => a n * z ^ n / (n.factorial : ℝ))
      ((1 / 2) * ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
        Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) *
          (2 * Real.cos x - 2 * Real.cos y) ^ 2 *
          (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2)) := by
  let K : ℝ → ℝ → ℝ := fun x y =>
    (2 * Real.cos x - 2 * Real.cos y) ^ 2 * (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2)
  let F : ℕ → ℝ → ℝ → ℝ := fun n x y =>
    (z ^ n / (n.factorial : ℝ)) * (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)) ^ n * K x y
  have hKbound : ∀ x y : ℝ, |K x y| ≤ 16 * (2 / π) ^ 2 := by
    intro x y
    dsimp [K]
    have h1 : |2 * Real.cos x - 2 * Real.cos y| ≤ 4 := by
      calc |2 * Real.cos x - 2 * Real.cos y| ≤ |2 * Real.cos x| + |2 * Real.cos y| := abs_sub _ _
        _ = 2 * |Real.cos x| + 2 * |Real.cos y| := by simp [abs_mul]
        _ ≤ 2 * 1 + 2 * 1 := by
            have := Real.abs_cos_le_one x
            have := Real.abs_cos_le_one y
            linarith
        _ = 4 := by norm_num
    have hsq : (2 * Real.cos x - 2 * Real.cos y) ^ 2 ≤ 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (2 * Real.cos x - 2 * Real.cos y)]
    have hs1 : |2 / π * Real.sin x ^ 2| ≤ 2 / π := by
      rw [abs_of_nonneg (by positivity)]
      have : Real.sin x ^ 2 ≤ 1 := Real.sin_sq_le_one x
      nlinarith [show (0 : ℝ) < 2 / π by positivity]
    have hs2 : |2 / π * Real.sin y ^ 2| ≤ 2 / π := by
      rw [abs_of_nonneg (by positivity)]
      have : Real.sin y ^ 2 ≤ 1 := Real.sin_sq_le_one y
      nlinarith [show (0 : ℝ) < 2 / π by positivity]
    calc |(2 * Real.cos x - 2 * Real.cos y) ^ 2 * (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2)|
        = (2 * Real.cos x - 2 * Real.cos y) ^ 2 * |2 / π * Real.sin x ^ 2| * |2 / π * Real.sin y ^ 2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 16 * (2 / π) * (2 / π) := by
          apply mul_le_mul (mul_le_mul hsq hs1 (abs_nonneg _) (by positivity)) hs2 (abs_nonneg _)
            (by positivity)
      _ = 16 * (2 / π) ^ 2 := by ring
  have hFbound : ∀ (n : ℕ) (x y : ℝ),
      ‖F n x y‖ ≤ (4 * |z|) ^ n / (n.factorial : ℝ) * (16 * (2 / π) ^ 2) := by
    intro n x y
    dsimp [F]
    simp only [abs_mul, abs_div, abs_pow, Nat.abs_cast]
    have hsum4 : |2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)| ≤ 4 := by
      calc |2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)|
          ≤ |2 * Real.cos (2 * x)| + |2 * Real.cos (2 * y)| := abs_add_le _ _
        _ = 2 * |Real.cos (2 * x)| + 2 * |Real.cos (2 * y)| := by simp [abs_mul]
        _ ≤ 2 * 1 + 2 * 1 := by
            have := Real.abs_cos_le_one (2 * x)
            have := Real.abs_cos_le_one (2 * y)
            linarith
        _ = 4 := by norm_num
    have hp4 : |2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)| ^ n ≤ 4 ^ n :=
      pow_le_pow_left₀ (abs_nonneg _) hsum4 n
    have hK := hKbound x y
    calc |z| ^ n / (n.factorial : ℝ) * |2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)| ^ n * |K x y|
        ≤ |z| ^ n / (n.factorial : ℝ) * 4 ^ n * (16 * (2 / π) ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hp4 (by positivity)) hK (abs_nonneg _)
            (by positivity)
      _ = (4 * |z|) ^ n / (n.factorial : ℝ) * (16 * (2 / π) ^ 2) := by
          rw [mul_pow]; ring
  let M : ℝ := 16 * (2 / π) ^ 2
  have hM : 0 ≤ M := by positivity
  have hcontF : ∀ (n : ℕ), Continuous (fun p : ℝ × ℝ => F n p.1 p.2) := by
    intro n
    dsimp [F, K]
    fun_prop
  have houter : HasSum (fun n : ℕ => ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, F n x y)
      (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
        Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) * K x y) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => (4 * |z|) ^ n / (n.factorial : ℝ) * M * π)
    · intro n
      have hc : Continuous (fun x => ∫ y in (0 : ℝ)..π, F n x y) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (hcontF n) 0 π
      exact hc.aestronglyMeasurable
    · intro n
      filter_upwards with x _
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := π) (C := (4 * |z|) ^ n / (n.factorial : ℝ) * M)
        (fun y _ => hFbound n x y)
      simpa [sub_zero, abs_of_pos Real.pi_pos] using hle
    · filter_upwards with x _
      exact ((real_summable_exp (4 * |z|)).mul_right M).mul_right π
    · exact intervalIntegrable_const
    · filter_upwards with x _
      apply intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => (4 * |z|) ^ n / (n.factorial : ℝ) * M)
      · intro n
        exact ((hcontF n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · intro n
        filter_upwards with y _
        exact hFbound n x y
      · filter_upwards with y _
        exact (real_summable_exp (4 * |z|)).mul_right M
      · exact intervalIntegrable_const
      · filter_upwards with y _
        have h0 := real_hasSum_exp (z * (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)))
        have h1 : (fun n : ℕ => F n x y) =
            fun n : ℕ => (z * (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y))) ^ n / (n.factorial : ℝ) * K x y := by
          funext n
          simp only [F, mul_pow]
          ring
        have hexp : Real.exp (z * (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y))) * K x y =
            Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) * K x y := by
          rw [← Real.exp_add]
          congr 2
          ring
        rw [h1, ← hexp]
        exact h0.mul_right (K x y)
  have heq : (fun n : ℕ => a n * z ^ n / (n.factorial : ℝ)) =
      fun n : ℕ => (1 / 2) * ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π, F n x y := by
    funext n
    unfold a
    have hpull : ∀ x : ℝ, (∫ y in (0 : ℝ)..π, F n x y) =
        (z ^ n / (n.factorial : ℝ)) * ∫ y in (0 : ℝ)..π,
          (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)) ^ n * K x y := by
      intro x
      have hfn : (fun y => F n x y) =
          fun y => (z ^ n / (n.factorial : ℝ)) * ((2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)) ^ n * K x y) := by
        funext y
        simp only [F]
        ring
      rw [hfn, intervalIntegral.integral_const_mul]
    simp_rw [hpull]
    rw [intervalIntegral.integral_const_mul]
    have hcongr : (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
        (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)) ^ n * K x y) =
        ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
          (2 * Real.cos (2 * x) + 2 * Real.cos (2 * y)) ^ n *
            (2 * Real.cos x - 2 * Real.cos y) ^ 2 *
            (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [K]
      ring
    rw [hcongr]
    ring
  have hout : (∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
        Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) * K x y) =
      ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
        Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) *
          (2 * Real.cos x - 2 * Real.cos y) ^ 2 *
          (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp only [K]
    ring
  rw [heq, ← hout]
  exact houter.mul_left (1 / 2)

end OMA.P_oeis_a138350

open OMA.S_oeis_a138350 OMA.P_oeis_a138350 Real intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_oeis_a138350.main := by
  intro z hz
  have hsum := double_integral_hasSum z
  let w : ℝ := 2 * z
  have hw : w ≠ 0 := mul_ne_zero (by norm_num) hz
  let A₀ : ℝ := ∫ t in (0 : ℝ)..π, Real.exp (w * Real.cos (2 * t)) * (2 / π * Real.sin t ^ 2)
  let A₁ : ℝ := ∫ t in (0 : ℝ)..π, Real.exp (w * Real.cos (2 * t)) * Real.cos t * (2 / π * Real.sin t ^ 2)
  let A₂ : ℝ := ∫ t in (0 : ℝ)..π, Real.exp (w * Real.cos (2 * t)) * Real.cos t ^ 2 * (2 / π * Real.sin t ^ 2)
  have hA₁ : A₁ = 0 := integral_cos_exp_odd w
  have hint0 : IntervalIntegrable (fun t => Real.exp (w * Real.cos (2 * t)) * (2 / π * Real.sin t ^ 2))
      MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint1 : IntervalIntegrable (fun t => Real.exp (w * Real.cos (2 * t)) * Real.cos t * (2 / π * Real.sin t ^ 2))
      MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have hint2 : IntervalIntegrable (fun t => Real.exp (w * Real.cos (2 * t)) * Real.cos t ^ 2 * (2 / π * Real.sin t ^ 2))
      MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  have hsplit : (1 / 2) * ∫ x in (0 : ℝ)..π, ∫ y in (0 : ℝ)..π,
      Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) *
        (2 * Real.cos x - 2 * Real.cos y) ^ 2 *
        (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2) =
      4 * A₂ * A₀ := by
    have hinner : ∀ x : ℝ, (∫ y in (0 : ℝ)..π,
        Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) *
          (2 * Real.cos x - 2 * Real.cos y) ^ 2 *
          (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2)) =
        4 * (Real.exp (w * Real.cos (2 * x)) * Real.cos x ^ 2 * (2 / π * Real.sin x ^ 2)) * A₀ -
        8 * (Real.exp (w * Real.cos (2 * x)) * Real.cos x * (2 / π * Real.sin x ^ 2)) * A₁ +
        4 * (Real.exp (w * Real.cos (2 * x)) * (2 / π * Real.sin x ^ 2)) * A₂ := by
      intro x
      let c₂ := 4 * (Real.exp (w * Real.cos (2 * x)) * Real.cos x ^ 2 * (2 / π * Real.sin x ^ 2))
      let c₁ := 8 * (Real.exp (w * Real.cos (2 * x)) * Real.cos x * (2 / π * Real.sin x ^ 2))
      let c₀ := 4 * (Real.exp (w * Real.cos (2 * x)) * (2 / π * Real.sin x ^ 2))
      have hfun : (fun y => Real.exp (2 * z * Real.cos (2 * x)) * Real.exp (2 * z * Real.cos (2 * y)) *
          (2 * Real.cos x - 2 * Real.cos y) ^ 2 *
          (2 / π * Real.sin x ^ 2) * (2 / π * Real.sin y ^ 2)) =
          fun y => c₂ * (Real.exp (w * Real.cos (2 * y)) * (2 / π * Real.sin y ^ 2)) -
            c₁ * (Real.exp (w * Real.cos (2 * y)) * Real.cos y * (2 / π * Real.sin y ^ 2)) +
            c₀ * (Real.exp (w * Real.cos (2 * y)) * Real.cos y ^ 2 * (2 / π * Real.sin y ^ 2)) := by
        funext y
        dsimp [c₂, c₁, c₀, w]
        ring
      rw [hfun, integral_add ((hint0.const_mul _).sub (hint1.const_mul _)) (hint2.const_mul _),
        integral_sub (hint0.const_mul _) (hint1.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
    simp_rw [hinner, hA₁, mul_zero, sub_zero]
    rw [integral_add ((hint2.const_mul _).mul_const _) ((hint0.const_mul _).mul_const _)]
    rw [integral_mul_const, integral_const_mul, integral_mul_const, integral_const_mul]
    change (1 / 2) * (4 * A₂ * A₀ + 4 * A₀ * A₂) = 4 * A₂ * A₀
    ring
  have hA₀ : A₀ = I0 (2 * z) - I1 (2 * z) := by
    have hfun : (fun t => Real.exp (w * Real.cos (2 * t)) * (2 / π * Real.sin t ^ 2)) =
        fun t => (1 / π) * (Real.exp (w * Real.cos (2 * t)) * (1 - Real.cos (2 * t))) := by
      funext t
      have hsin : 2 * Real.sin t ^ 2 = 1 - Real.cos (2 * t) := by
        have := Real.cos_two_mul' t
        have := Real.sin_sq_add_cos_sq t
        linarith
      calc Real.exp (w * Real.cos (2 * t)) * (2 / π * Real.sin t ^ 2)
          = (1 / π) * (Real.exp (w * Real.cos (2 * t)) * (2 * Real.sin t ^ 2)) := by ring
        _ = (1 / π) * (Real.exp (w * Real.cos (2 * t)) * (1 - Real.cos (2 * t))) := by rw [hsin]
    have h2 : A₀ = (1 / π) * ∫ t in (0 : ℝ)..π, Real.exp (w * Real.cos t) * (1 - Real.cos t) := by
      dsimp [A₀]
      rw [hfun, integral_const_mul]
      congr 1
      exact integral_two_mul_cos (fun c => Real.exp (w * c) * (1 - c))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (continuous_const.sub continuous_id))
    rw [h2]
    have hi1 : IntervalIntegrable (fun t => Real.exp (w * Real.cos t)) MeasureTheory.volume 0 π :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hi2 : IntervalIntegrable (fun t => Real.exp (w * Real.cos t) * Real.cos t)
        MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
    have hsub : (fun t => Real.exp (w * Real.cos t) * (1 - Real.cos t)) =
        fun t => Real.exp (w * Real.cos t) - Real.exp (w * Real.cos t) * Real.cos t := by
      funext t; ring
    rw [hsub, integral_sub hi1 hi2, mul_sub, eq_I0 w, eq_I1 w]
  have hA₂ : A₂ = (1 / (4 * z)) * I1 (2 * z) := by
    have hfun : (fun t => Real.exp (w * Real.cos (2 * t)) * Real.cos t ^ 2 * (2 / π * Real.sin t ^ 2)) =
        fun t => (1 / (2 * π)) * (Real.exp (w * Real.cos (2 * t)) * (1 - Real.cos (2 * t) ^ 2)) := by
      funext t
      have hsq : 4 * Real.cos t ^ 2 * Real.sin t ^ 2 = 1 - Real.cos (2 * t) ^ 2 := by
        have := Real.sin_two_mul t
        have h1 : Real.sin (2 * t) ^ 2 = (2 * Real.sin t * Real.cos t) ^ 2 := by rw [this]
        have h2 := Real.sin_sq_add_cos_sq (2 * t)
        linarith
      calc Real.exp (w * Real.cos (2 * t)) * Real.cos t ^ 2 * (2 / π * Real.sin t ^ 2)
          = (1 / (2 * π)) * (Real.exp (w * Real.cos (2 * t)) * (4 * Real.cos t ^ 2 * Real.sin t ^ 2)) := by ring
        _ = (1 / (2 * π)) * (Real.exp (w * Real.cos (2 * t)) * (1 - Real.cos (2 * t) ^ 2)) := by rw [hsq]
    have h2 : A₂ = (1 / (2 * π)) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * (1 - Real.cos θ ^ 2) := by
      dsimp [A₂]
      rw [hfun, integral_const_mul]
      congr 1
      exact integral_two_mul_cos (fun c => Real.exp (w * c) * (1 - c ^ 2))
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_const.sub (continuous_id.pow 2)))
    have hsin : (fun θ => Real.exp (w * Real.cos θ) * (1 - Real.cos θ ^ 2)) =
        fun θ => Real.exp (w * Real.cos θ) * Real.sin θ ^ 2 := by
      funext θ
      have := Real.sin_sq_add_cos_sq θ
      congr 1
      linarith
    rw [h2, hsin, integral_sin_sq_exp w hw]
    rw [show (1 / (2 * π)) * ((1 / w) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ) =
        (1 / (2 * w)) * ((1 / π) * ∫ θ in (0 : ℝ)..π, Real.exp (w * Real.cos θ) * Real.cos θ) by ring]
    rw [eq_I1 w]
    dsimp [w]
    ring
  rw [hsplit, hA₀, hA₂] at hsum
  have hfinal : 4 * ((1 / (4 * z)) * I1 (2 * z)) * (I0 (2 * z) - I1 (2 * z)) =
      I1 (2 * z) * (I0 (2 * z) - I1 (2 * z)) / z := by
    field_simp
  rwa [hfinal] at hsum
