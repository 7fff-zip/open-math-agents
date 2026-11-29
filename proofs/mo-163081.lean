import OMAStatements.S_mo_163081

namespace OMA.P_mo_163081

open MeasureTheory ProbabilityTheory

/-- The geometric law on `ℕ` with weights `2^{-(n+1)}`. -/
noncomputable def geom : Measure ℕ :=
  Measure.sum (fun n : ℕ => ((2 : ENNReal)⁻¹ ^ (n + 1)) • Measure.dirac n)

instance : IsProbabilityMeasure geom := by
  constructor
  simp only [geom, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel] <;> norm_num

lemma deriv_sin_mul (n : ℕ) : deriv (fun z : ℝ => Real.sin (z * n)) 0 = n := by
  have h := ((hasDerivAt_id (0:ℝ)).mul_const (n:ℝ)).sin
  simp at h
  simpa using h.deriv

end OMA.P_mo_163081

open OMA.P_mo_163081 MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_163081.main) := by
  intro H
  let f : ℝ → ℕ → ℝ := fun z n => Real.sin (z * n)
  have hdiff : ∀ n, Differentiable ℝ (fun z => f z n) := fun n =>
    (differentiable_id.mul_const _).sin
  have hmeas : ∀ z, Measurable (f z) := fun z => measurable_from_nat
  have hsub : ∀ z, ∃ c, HasSubgaussianMGF (fun n => f z n - ∫ m, f z m ∂geom) c geom := by
    intro z
    exact ⟨_, hasSubgaussianMGF_of_mem_Icc (a := -1) (b := 1) (hmeas z).aemeasurable
      (Filter.Eventually.of_forall fun n => ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)⟩
  obtain ⟨c, hc⟩ := H ℕ geom f hdiff hmeas hsub 0
  simp only [f, deriv_sin_mul] at hc
  set m := ∫ k, (k : ℝ) ∂geom
  have hint := hc.integrable_exp_mul 1
  rw [geom, integrable_sum_measure_iff] at hint
  have hs := hint.2
  simp only [integral_smul_measure, integral_dirac, one_mul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), smul_eq_mul] at hs
  have ht := hs.tendsto_atTop_zero
  have hpos : ∀ n : ℕ, Real.exp (-m) / 2 ≤
      ((2 : ENNReal)⁻¹ ^ (n + 1)).toReal * Real.exp ((n:ℝ) - m) := by
    intro n
    rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Real.exp_sub]
    have h2 : (2:ℝ) ^ n ≤ Real.exp n := by
      rw [← Real.exp_one_pow, ← Real.rpow_natCast, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow (by norm_num) _ (by positivity)
      have := Real.add_one_le_exp (1:ℝ)
      linarith
    have he := Real.exp_pos (-m)
    rw [Real.exp_neg] at he ⊢
    rw [pow_succ, inv_pow]
    have hp : (0:ℝ) < 2 ^ n := by positivity
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    calc (Real.exp m)⁻¹ = (2 ^ n)⁻¹ * 2 ^ n * (Real.exp m)⁻¹ := by field_simp
      _ ≤ (2 ^ n)⁻¹ * Real.exp n * (Real.exp m)⁻¹ := by gcongr
      _ = _ := by field_simp
  have hlim := ge_of_tendsto' ht hpos
  have := Real.exp_pos (-m)
  linarith
