import OMAStatements.S_mo_320970

/-! Disproof of the converse, with `p = 1` (the example of the MathOverflow answer).
`X` takes the value `2 ^ (n + 1)` with probability `2⁻¹ ^ (n + 1)`, and `Y = U⁻¹` with `U`
uniform on `[1, 2]` (density `y ^ (-2)` on `[1/2, 1]`). Then `P(XY > t) = 1 / t` for `t ≥ 1`
and `E[Y] = log 2`, so (iii) holds with `C = 1 / log 2`, while `t * P(X > t)` equals `1` at
`t = 2 ^ k` and `3 / 2` at `t = 3 * 2 ^ k`, so (i) fails for every `C`. -/

open MeasureTheory Filter Topology

namespace MO320970Aux

/-- Law of `X`: the atom `2 ^ (n + 1)` carries mass `2⁻¹ ^ (n + 1)`. -/
noncomputable def muX : Measure ℝ :=
  Measure.sum (fun n : ℕ => ((2⁻¹ : ENNReal) ^ (n + 1)) • Measure.dirac ((2 : ℝ) ^ (n + 1)))

/-- Law of `Y = U⁻¹` with `U` uniform on `[1, 2]`, i.e. density `y ^ (-2)` on `[1/2, 1]`. -/
noncomputable def nuY : Measure ℝ :=
  Measure.map (fun u : ℝ => u⁻¹) (volume.restrict (Set.Icc (1 : ℝ) 2))

theorem tail_sum (m : ℕ) (f : ℕ → ENNReal)
    (hf : ∀ n, m ≤ n → f n = (2⁻¹ : ENNReal) ^ (n + 1)) :
    ∑' n, f n = (∑ n ∈ Finset.range m, f n) + (2⁻¹ : ENNReal) ^ m := by
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := m)]
  congr 1
  have h : ∀ i, f (i + m) = (2⁻¹ : ENNReal) ^ (m + 1) * (2⁻¹) ^ i := by
    intro i
    rw [hf _ (by omega), ← pow_add]
    congr 1
    omega
  simp_rw [h, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
    pow_succ, mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

theorem muX_apply (s : Set ℝ) (hs : MeasurableSet s) :
    muX s = ∑' n : ℕ, (2⁻¹ : ENNReal) ^ (n + 1) * s.indicator 1 ((2 : ℝ) ^ (n + 1)) := by
  simp [muX, Measure.sum_apply _ hs, Measure.smul_apply, Measure.dirac_apply' _ hs]

instance muX_prob : IsProbabilityMeasure muX := by
  constructor
  rw [muX_apply _ MeasurableSet.univ, tail_sum 0 _ (fun n _ => by simp)]
  simp

theorem muX_Ioi (t : ℝ) (m : ℕ) (h : ∀ n : ℕ, t < (2 : ℝ) ^ (n + 1) ↔ m ≤ n) :
    muX (Set.Ioi t) = (2⁻¹ : ENNReal) ^ m := by
  rw [muX_apply _ measurableSet_Ioi,
    tail_sum m _ (fun n hn => by simp [(h n).2 hn])]
  rw [Finset.sum_eq_zero (fun n hn => by
    have : ¬ t < (2 : ℝ) ^ (n + 1) := fun h' => by
      have := (h n).1 h'
      simp at hn
      omega
    simp [this])]
  simp

theorem muX_neg : muX (Set.Iio 0) = 0 := by
  rw [muX_apply _ measurableSet_Iio, ENNReal.tsum_eq_zero]
  intro n
  have : ¬ (2 : ℝ) ^ (n + 1) < 0 := not_lt.2 (by positivity)
  simp [this]

theorem nuY_apply (s : Set ℝ) (hs : MeasurableSet s) :
    nuY s = volume ((fun u : ℝ => u⁻¹) ⁻¹' s ∩ Set.Icc 1 2) := by
  rw [nuY, Measure.map_apply measurable_inv hs, Measure.restrict_apply (measurable_inv hs)]

instance unif_prob : IsProbabilityMeasure (volume.restrict (Set.Icc (1 : ℝ) 2)) :=
  ⟨by simp [Real.volume_Icc]; norm_num⟩

instance nuY_prob : IsProbabilityMeasure nuY :=
  Measure.isProbabilityMeasure_map measurable_inv.aemeasurable

theorem nuY_neg : nuY (Set.Iio 0) = 0 := by
  rw [nuY_apply _ measurableSet_Iio]
  convert measure_empty (μ := (volume : Measure ℝ))
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio, Set.mem_Icc,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have : 0 < u := by linarith
  have := inv_pos.2 this
  linarith

theorem nuY_Ioi_eq_zero (t : ℝ) (ht : 1 ≤ t) : nuY (Set.Ioi t) = 0 := by
  rw [nuY_apply _ measurableSet_Ioi]
  convert measure_empty (μ := (volume : Measure ℝ))
  ext u
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, Set.mem_Icc,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  have : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
  linarith

theorem nuY_ac : nuY ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk (fun s hs h0 => ?_)
  rw [nuY_apply s hs]
  apply measure_mono_null (t := (fun y : ℝ => y⁻¹) '' (s ∩ {y | y ≠ 0}))
  · rintro u ⟨hu, hu1, hu2⟩
    refine ⟨u⁻¹, ⟨hu, ?_⟩, inv_inv u⟩
    have : 0 < u := by linarith
    exact (inv_pos.2 this).ne'
  · exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiableOn_inv.mono Set.inter_subset_right) (measure_mono_null Set.inter_subset_left h0)

theorem nuY_mean : ∫ y, y ^ (1 : ℝ) ∂nuY = Real.log 2 := by
  simp only [Real.rpow_one]
  rw [nuY, integral_map (f := fun y : ℝ => y) measurable_inv.aemeasurable
    measurable_id'.aestronglyMeasurable]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    integral_inv_of_pos (by norm_num) (by norm_num)]
  norm_num

theorem prod_apply_xy (t : ℝ) :
    (muX.prod nuY) {z : ℝ × ℝ | t < z.1 * z.2} =
      ∑' n : ℕ, (2⁻¹ : ENNReal) ^ (n + 1) * nuY {y | t < (2 : ℝ) ^ (n + 1) * y} := by
  have hS : MeasurableSet {z : ℝ × ℝ | t < z.1 * z.2} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [Measure.prod_apply hS, muX, lintegral_sum_measure]
  congr 1
  ext n
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

theorem nuY_mul (c t : ℝ) :
    nuY {y | t < c * y} = volume ({u : ℝ | t < c / u} ∩ Set.Icc 1 2) := by
  have hS : MeasurableSet {y : ℝ | t < c * y} := measurableSet_lt measurable_const (by fun_prop)
  rw [nuY_apply _ hS]
  rfl

theorem piece_zero (c t : ℝ) (hc0 : 0 < c) (hc : c ≤ t) : nuY {y | t < c * y} = 0 := by
  rw [nuY_mul]
  convert measure_empty (μ := (volume : Measure ℝ))
  ext u
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro h1 h2 _
  have u0 : 0 < u := by linarith
  rw [lt_div_iff₀ u0] at h1
  nlinarith

theorem piece_one (c t : ℝ) (ht : 0 < t) (hc : 2 * t < c) : nuY {y | t < c * y} = 1 := by
  rw [nuY_mul]
  have : {u : ℝ | t < c / u} ∩ Set.Icc 1 2 = Set.Icc 1 2 := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      rw [lt_div_iff₀ (by linarith)]
      nlinarith
  rw [this, Real.volume_Icc]
  norm_num

theorem piece_mid (c t : ℝ) (ht : 0 < t) (h2 : c ≤ 2 * t) :
    nuY {y | t < c * y} = ENNReal.ofReal (c / t - 1) := by
  rw [nuY_mul]
  have : {u : ℝ | t < c / u} ∩ Set.Icc 1 2 = Set.Ico 1 (c / t) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨h, hu1, hu2⟩
      rw [lt_div_iff₀ (by linarith)] at h
      refine ⟨hu1, ?_⟩
      rw [lt_div_iff₀ ht]
      linarith
    · rintro ⟨hu1, hu2⟩
      rw [lt_div_iff₀ ht] at hu2
      refine ⟨?_, hu1, ?_⟩
      · rw [lt_div_iff₀ (by linarith)]
        linarith
      · nlinarith
  rw [this, Real.volume_Ico]

theorem prod_tail (t : ℝ) (ht : 1 ≤ t) :
    (muX.prod nuY) {z : ℝ × ℝ | t < z.1 * z.2} = ENNReal.ofReal (1 / t) := by
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ht one_lt_two
  have t0 : 0 < t := by linarith
  rw [prod_apply_xy, tail_sum (k + 1) _ (fun n hn => by
    rw [piece_one _ _ t0 ?_, mul_one]
    calc 2 * t < 2 * 2 ^ (k + 1) := by linarith
      _ = 2 ^ (k + 2) := by ring
      _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega))]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn => by
    simp only [Finset.mem_range] at hn
    rw [piece_zero _ _ (by positivity) ?_, mul_zero]
    calc (2 : ℝ) ^ (n + 1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two (by omega)
      _ ≤ t := hk1)]
  rw [piece_mid _ _ t0 (by
    calc (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      _ ≤ 2 * t := by linarith), zero_add]
  have e : (2⁻¹ : ENNReal) ^ (k + 1) = ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hnn : 0 ≤ (2 : ℝ) ^ (k + 1) / t - 1 := by
    rw [sub_nonneg, le_div_iff₀ t0]
    linarith
  rw [e, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg (by positivity) hnn) (by positivity)]
  congr 1
  rw [inv_pow]
  field_simp
  ring

theorem muX_pow (k : ℕ) : (2 : ℝ) ^ k * (muX (Set.Ioi ((2 : ℝ) ^ k))).toReal = 1 := by
  rw [muX_Ioi _ k (fun n => by rw [pow_lt_pow_iff_right₀ one_lt_two]; omega),
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow,
    mul_inv_cancel₀ (by positivity)]

theorem muX_three (k : ℕ) :
    3 * (2 : ℝ) ^ k * (muX (Set.Ioi (3 * (2 : ℝ) ^ k))).toReal = 3 / 2 := by
  have p0 : (0 : ℝ) < 2 ^ k := by positivity
  rw [muX_Ioi _ (k + 1) (fun n => by
    constructor
    · intro h
      by_contra hn
      have h' : (2 : ℝ) ^ (n + 1) ≤ 2 ^ (k + 1) := pow_le_pow_right₀ one_le_two (by omega)
      have e : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by ring
      linarith
    · intro hn
      have h' : (2 : ℝ) ^ (k + 2) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by omega)
      have e : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
      linarith)]
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_pow, pow_succ]
  field_simp

end MO320970Aux

open MO320970Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_320970.main) := by
  intro h
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hii : ∀ q : ℝ, 0 < q →
      Tendsto (fun t : ℝ => t ^ q * (nuY (Set.Ioi t)).toReal) atTop (𝓝 0) := by
    intro q _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [nuY_Ioi_eq_zero t ht]
    simp
  have hiii : Tendsto (fun t : ℝ => t ^ (1 : ℝ) *
      ((muX.prod nuY) {z : ℝ × ℝ | t < z.1 * z.2}).toReal) atTop
      (𝓝 (1 / Real.log 2 * ∫ y, y ^ (1 : ℝ) ∂nuY)) := by
    rw [nuY_mean, one_div_mul_cancel hlog.ne']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [prod_tail t ht, ENNReal.toReal_ofReal (by positivity), Real.rpow_one]
    field_simp
  have hi := h 1 one_pos muX nuY inferInstance inferInstance muX_neg nuY_neg nuY_ac hii _ hiii
  have h1 := hi.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have h2 := hi.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop
    (by norm_num : (0 : ℝ) < 3))
  have e1 : (fun t : ℝ => t ^ (1 : ℝ) * (muX (Set.Ioi t)).toReal) ∘ (fun k : ℕ => (2 : ℝ) ^ k) =
      fun _ => 1 := by
    funext k
    simp only [Function.comp, Real.rpow_one]
    exact muX_pow k
  have e2 : (fun t : ℝ => t ^ (1 : ℝ) * (muX (Set.Ioi t)).toReal) ∘
      (fun k : ℕ => 3 * (2 : ℝ) ^ k) = fun _ => 3 / 2 := by
    funext k
    simp only [Function.comp, Real.rpow_one]
    exact muX_three k
  rw [e1] at h1
  rw [e2] at h2
  have := tendsto_nhds_unique tendsto_const_nhds h1
  have := tendsto_nhds_unique tendsto_const_nhds h2
  linarith
