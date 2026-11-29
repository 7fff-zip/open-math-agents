import OMAStatements.S_oeis_a263190

/-!
# A263190: inversion of the factorial convolution

Normalize the coefficients by $(n!)^2$ and multiply the resulting series by
the formal exponential. If the new coefficients approach one, convolution
with the absolutely summable coefficients of $\exp(-x)$ recovers the
original limit $1/e$. Existence, parity, and the forward estimate with
nonnegativity are separate hypotheses.
-/

namespace OMA.R_oeis_a263190_R1

open OMA.S_oeis_a263190 PowerSeries Filter Topology

/-- The defining factorial diagonal has an integral solution. -/
def H1 : Prop := ∃ A : PowerSeries ℤ, IsGF A

/-- The positive odd-coefficient indices are twice a fibbinary number plus one. -/
def H2 : Prop := ∀ A : PowerSeries ℤ, IsGF A →
  ∀ k : ℕ, 0 < k → (Odd (coeff k A) ↔ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1)

/-- Nonnegativity and the forward estimate for the factorial convolution. -/
def H3 : Prop := ∀ A : PowerSeries ℤ, IsGF A →
  let B := PowerSeries.mk fun n : ℕ => ((coeff n A : ℤ) : ℝ) / (n.factorial : ℝ)^2
  (∀ n : ℕ, 0 ≤ coeff n A) ∧
    Tendsto (fun n => coeff n (B * PowerSeries.exp ℝ)) atTop (𝓝 1)

theorem inverse_factorial_convolution (B : PowerSeries ℝ) (n : ℕ) :
    coeff n B = ∑ j ∈ Finset.range (n+1),
      coeff j (evalNegHom (exp ℝ)) * coeff (n-j) (B * exp ℝ) := by
  have h : evalNegHom (exp ℝ) * (B * exp ℝ) = B := by
    calc
      _ = B * (exp ℝ * evalNegHom (exp ℝ)) := by ring
      _ = _ := by rw [exp_mul_exp_neg_eq_one, mul_one]
  rw [← congrArg (coeff n) h, coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

/-- An absolutely summable kernel preserves limits under one-sided convolution. -/
theorem convolution_limit (f w : ℕ → ℝ) (L C : ℝ)
    (hf : Tendsto f atTop (𝓝 L)) (hb : ∀ n, ‖f n‖ ≤ C)
    (hw : Summable fun j => ‖w j‖) :
    Tendsto (fun n => ∑ j ∈ Finset.range (n+1), w j * f (n-j)) atTop
      (𝓝 ((∑' j, w j) * L)) := by
  let term (n j : ℕ) := if j ≤ n then w j * f (n-j) else 0
  have hdom (n j : ℕ) : ‖term n j‖ ≤ ‖w j‖ * C := by
    have hc : 0 ≤ C := (norm_nonneg (f 0)).trans (hb 0)
    dsimp [term]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) hc
  have hlim (j : ℕ) : Tendsto (fun n => term n j) atTop (𝓝 (w j * L)) := by
    apply Tendsto.congr' _ (tendsto_const_nhds.mul (hf.comp (tendsto_sub_atTop_nat j)))
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [term, hn]
  have t := tendsto_tsum_of_dominated_convergence (hw.mul_right C) hlim
    (Eventually.of_forall hdom)
  rw [tsum_mul_right] at t
  apply t.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [term, show j ≤ n by omega]
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp [term, show ¬ j ≤ n by omega]

/-- If the coefficients after multiplication by the formal exponential
converge to one, the original coefficients converge to the reciprocal of `e`. -/
theorem inverse_factorial_limit (B : PowerSeries ℝ)
    (h : Tendsto (fun n => coeff n (B * exp ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => coeff n B) atTop (𝓝 (1 / Real.exp 1)) := by
  let F := fun n => coeff n (B * exp ℝ)
  have bounded := Metric.isBounded_range_of_tendsto F h
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.mp bounded)
  let w := fun j => coeff j (evalNegHom (exp ℝ))
  have weight (j : ℕ) : w j = (-1 : ℝ)^j / j.factorial := by
    simp [w, evalNegHom, coeff_rescale, coeff_exp, div_eq_mul_inv]
  have hs : Summable fun j => ‖w j‖ := by
    simpa [weight, norm_div, norm_pow] using
      (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  have hsum : ∑' j, w j = Real.exp (-1) := by
    simp_rw [weight]
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
  have t := convolution_limit F w 1 C h (fun n => hC _ ⟨n, rfl⟩) hs
  rw [hsum, mul_one, Real.exp_neg, one_div] at *
  apply t.congr
  intro n
  exact (inverse_factorial_convolution B n).symm


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263190.main := by
  intro h1 h2 h3
  refine ⟨h1, fun A hA => ?_⟩
  obtain ⟨hnonneg, hlim⟩ := h3 A hA
  exact ⟨by simpa only [coeff_mk] using inverse_factorial_limit _ hlim, hnonneg, h2 A hA⟩

end OMA.R_oeis_a263190_R1
