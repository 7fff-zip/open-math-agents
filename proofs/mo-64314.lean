import OMAStatements.S_mo_64314

-- Disproof for MathOverflow 64314 (variant of the accepted answer's example): μ_n = δ_{a_n} - δ_{b_n}
-- with sin(a_n²) = 1, sin(b_n²) = -1 and a_n - b_n → 0. Fourier transforms → 0, so a weak limit would be
-- the zero measure (charFun injectivity), but ∫ sin(x²) dμ_n = 2 for every n.

namespace OMA.P64314
open MeasureTheory Filter Topology OMA.S_mo_64314 Real

/-- Atoms where `sin (x²) = 1`. -/
noncomputable def a (n : ℕ) : ℝ := √(2 * π * (n + 1) + π / 2)
/-- Atoms where `sin (x²) = -1`. -/
noncomputable def b (n : ℕ) : ℝ := √(2 * π * (n + 1) - π / 2)

theorem b_rad (n : ℕ) : 0 ≤ 2 * π * (n + 1) - π / 2 := by
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [pi_pos]

theorem sin_a (n : ℕ) : sin (a n ^ 2) = 1 := by
  rw [a, sq_sqrt (by positivity),
    show 2 * π * (n + 1) + π / 2 = π / 2 + ((n + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
    sin_add_nat_mul_two_pi, sin_pi_div_two]

theorem sin_b (n : ℕ) : sin (b n ^ 2) = -1 := by
  rw [b, sq_sqrt (b_rad n),
    show 2 * π * (n + 1) - π / 2 = -(π / 2) + ((n + 1 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
    sin_add_nat_mul_two_pi, sin_neg, sin_pi_div_two]

theorem gap_tendsto : Tendsto (fun n => a n - b n) atTop (𝓝 0) := by
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    simp only [Function.comp, a]
    apply Real.sqrt_le_sqrt
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [pi_gt_three]
  have hlim : Tendsto (fun n => π / a n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hlim
  · simp only [a, b]; linarith [Real.sqrt_le_sqrt (show 2 * π * (n + 1) - π / 2 ≤
      2 * π * (n + 1) + π / 2 by linarith [pi_pos])]
  · have hb0 : 0 ≤ b n := Real.sqrt_nonneg _
    have hab : b n ≤ a n := Real.sqrt_le_sqrt (by linarith [pi_pos])
    have hapos : 0 < a n := Real.sqrt_pos.2 (by positivity)
    have hsq : a n ^ 2 - b n ^ 2 = π := by
      rw [a, b, sq_sqrt (by positivity), sq_sqrt (b_rad n)]; ring
    rw [le_div_iff₀ hapos]
    nlinarith

noncomputable def g : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => sin (x ^ 2), by fun_prop⟩ 2 fun x y => by
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have h1 := abs_sin_le_one (x ^ 2)
    have h2 := abs_sin_le_one (y ^ 2)
    calc |sin (x ^ 2) - sin (y ^ 2)| ≤ |sin (x ^ 2)| + |sin (y ^ 2)| := abs_sub _ _
      _ ≤ 2 := by linarith

end OMA.P64314

open MeasureTheory Filter Topology OMA.P64314 Real in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64314.main) := by
  intro H
  have hconv : ∀ t : ℝ, Tendsto (fun n => charFun (Measure.dirac (a n)) t -
      charFun (Measure.dirac (b n)) t) atTop (𝓝 ((fun _ => (0 : ℂ)) t)) := by
    intro t
    have hc : Tendsto (fun n => Complex.exp (↑t * (↑(a n) - ↑(b n)) * Complex.I) - 1) atTop
        (𝓝 0) := by
      have hcont : Continuous (fun u : ℝ => Complex.exp (↑t * ↑u * Complex.I) - 1) := by
        fun_prop
      have := (hcont.tendsto 0).comp gap_tendsto
      simpa [Function.comp_def] using this
    refine squeeze_zero_norm (fun n => le_of_eq ?_) (by simpa using hc.norm)
    rw [charFun_apply_real, charFun_apply_real, integral_dirac, integral_dirac]
    have : Complex.exp (↑t * ↑(a n) * Complex.I) - Complex.exp (↑t * ↑(b n) * Complex.I) =
        Complex.exp (↑(t * b n) * Complex.I) *
          (Complex.exp (↑t * (↑(a n) - ↑(b n)) * Complex.I) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one]
      congr 2 <;> push_cast <;> ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨P₀, N₀, hP, hN, hf, hw⟩ := H (fun n => Measure.dirac (a n))
    (fun n => Measure.dirac (b n)) (fun n => inferInstance) (fun n => inferInstance)
    (fun _ => 0) hconv continuousAt_const
  have hPN : P₀ = N₀ := Measure.ext_of_charFun (funext fun t => sub_eq_zero.1 (hf t))
  have h2 := hw g
  simp only [integral_dirac, hPN, sub_self] at h2
  have hval : ∀ n, g (a n) - g (b n) = 2 := by
    intro n
    simp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, sin_a, sin_b]
    norm_num
  simp only [hval] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this
