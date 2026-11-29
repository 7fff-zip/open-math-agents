import OMAStatements.S_mo_389962
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic

open MeasureTheory Set OMA.S_mo_389962

private def cusp : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo 0 (z.1 ^ 2)}

private def domain : Set (Fin 2 → ℝ) := {x | (x 0, x 1) ∈ cusp}

private theorem cusp_open : IsOpen cusp :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (continuous_fst.pow 2)))

private theorem cusp_subset_square : cusp ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  intro z hz
  have h : z.1 ^ 2 < 1 := pow_lt_one₀ hz.1.1.le hz.1.2 (by decide)
  exact ⟨hz.1, hz.2.1, hz.2.2.trans h⟩

private theorem domain_frontier : (0 : Fin 2 → ℝ) ∈ frontier (closure domain) := by
  rw [frontier, closure_closure]
  refine ⟨Metric.mem_closure_iff.mpr ?_, ?_⟩
  · intro ε hε
    let t := min (ε / 2) (1 / 2)
    have ht : 0 < t := lt_min (by linarith) (by norm_num)
    have htε : t < ε := (min_le_left _ _).trans_lt (by linarith)
    have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hsq : 0 < t ^ 2 / 2 := by positivity
    have hst : t ^ 2 / 2 < t := by nlinarith [mul_pos ht (sub_pos.mpr ht1)]
    let z : Fin 2 → ℝ := ![t, t ^ 2 / 2]
    refine ⟨z, ?_, ?_⟩
    · change (t, t ^ 2 / 2) ∈ cusp
      exact ⟨⟨ht, ht1⟩, ⟨hsq, by linarith⟩⟩
    · rw [dist_comm, dist_zero_right, pi_norm_lt_iff hε, Fin.forall_fin_two]
      change ‖t‖ < ε ∧ ‖t ^ 2 / 2‖ < ε
      simpa only [Real.norm_eq_abs, abs_of_pos ht, abs_of_pos hsq] using
        And.intro htε (hst.trans htε)
  · have hsubset : closure domain ⊆ {z : Fin 2 → ℝ | 0 ≤ z 0} :=
      closure_minimal (fun _ hz => hz.1.1.le) (isClosed_le continuous_const (continuous_apply 0))
    intro h
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    let z : Fin 2 → ℝ := ![-(ε / 2), 0]
    have hz : z ∈ Metric.ball (0 : Fin 2 → ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε, Fin.forall_fin_two]
      change ‖-(ε / 2)‖ < ε ∧ ‖(0 : ℝ)‖ < ε
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2), norm_zero]
      exact ⟨by linarith, hε⟩
    have hbad : 0 ≤ -(ε / 2) := hsubset (hball hz)
    linarith

private noncomputable def kernel (r x : ℝ) : ℝ := (r + x ^ 2)⁻¹

private theorem kernel_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ kernel r x :=
  inv_nonneg.mpr (by positivity)

private theorem kernel_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : ℝ × ℝ => kernel r z.1) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  have hc : Continuous (fun z : ℝ × ℝ => kernel r z.1) :=
    (continuous_const.add (continuous_fst.pow 2)).inv₀ fun z =>
      ne_of_gt (add_pos_of_pos_of_nonneg hr (sq_nonneg z.1))
  apply (hc.continuousOn.integrableOn_compact (K := Icc (0, 0) (1, 1)) isCompact_Icc).mono_set
  exact fun z hz => ⟨⟨hz.1.1.le, hz.2.1.le⟩, ⟨hz.1.2.le, hz.2.2.le⟩⟩

private theorem change_coordinates (U : Set (ℝ × ℝ)) (hU : MeasurableSet U) (r : ℝ) :
    J (0 : Fin 2 → ℕ) (fun _ : Fin 1 => ![2, 0]) 1 0
        {x | (x 0, x 1) ∈ U} r =
      ∫ z in U, kernel r z.1 := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have hpre : MeasurableSet {x : Fin 2 → ℝ | (x 0, x 1) ∈ U} := e.measurable hU
  have hAbs (x : ℝ) : |x ^ 2| = x ^ 2 := abs_of_nonneg (sq_nonneg x)
  unfold J
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, abs_one, pow_one,
    Fin.sum_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_one, hAbs, one_div]
  rw [← integral_indicator hpre, ← integral_indicator hU]
  exact he.integral_comp e.measurableEmbedding (U.indicator fun z => kernel r z.1)

private theorem constant_interval (c b : ℝ) (hb : 0 ≤ b) :
    (∫ _ in Ioo (0 : ℝ) b, c) = b * c := by
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hb]

-- The vertical slice at x has length x² whenever 0 < x < 1.
private theorem cusp_bound {r : ℝ} (hr : 0 < r) :
    (∫ z in cusp, kernel r z.1) ≤ 1 := by
  have hU := cusp_open.measurableSet
  have hI := (kernel_integrable hr).mono_set cusp_subset_square
  rw [← integral_indicator hU, Measure.volume_eq_prod,
    integral_prod _ (hI.integrable_indicator hU)]
  have hslice (x : ℝ) :
      (∫ y, cusp.indicator (fun z : ℝ × ℝ => kernel r z.1) (x, y)) =
        (Ioo (0 : ℝ) 1).indicator (fun x => x ^ 2 * kernel r x) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have he : (fun y => cusp.indicator (fun z : ℝ × ℝ => kernel r z.1) (x, y)) =
          (Ioo (0 : ℝ) (x ^ 2)).indicator (fun _ => kernel r x) := by
        funext y
        by_cases hy : y ∈ Ioo (0 : ℝ) (x ^ 2)
        · rw [indicator_of_mem (show (x, y) ∈ cusp from ⟨hx, hy⟩), indicator_of_mem hy]
        · rw [indicator_of_notMem (show (x, y) ∉ cusp from fun h => hy h.2),
            indicator_of_notMem hy]
      rw [he, integral_indicator measurableSet_Ioo, constant_interval _ _ (sq_nonneg x)]
    · rw [indicator_of_notMem hx]
      have he : (fun y => cusp.indicator (fun z : ℝ × ℝ => kernel r z.1) (x, y)) =
          fun _ : ℝ => 0 := by
        funext y
        exact indicator_of_notMem (show (x, y) ∉ cusp from fun h => hx h.1) _
      simp [he]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo]
  calc
    _ ≤ ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun x => mul_nonneg (sq_nonneg x) (kernel_nonneg hr x)
      · exact integrableOn_const (by simp [Real.volume_Ioo])
      · apply ae_of_all
        intro x
        change x ^ 2 * (r + x ^ 2)⁻¹ ≤ 1
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < r + x ^ 2), one_mul]
        linarith
    _ = 1 := by rw [constant_interval _ _ zero_le_one, mul_one]

-- The strip 0 < x < t gives the lower bound for r = t².
private theorem square_lower {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (2 * t)⁻¹ ≤ ∫ z in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1, kernel (t ^ 2) z.1 := by
  let U := Ioo (0 : ℝ) t ×ˢ Ioo (0 : ℝ) 1
  have hsub : U ⊆ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 :=
    fun z hz => ⟨⟨hz.1.1, hz.1.2.trans ht1⟩, hz.2⟩
  have hI := kernel_integrable (show 0 < t ^ 2 by positivity)
  have hIc : IntegrableOn (fun _ : ℝ × ℝ => (2 * t ^ 2)⁻¹) U := by
    exact integrableOn_const (by simp [U, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo])
  have hvalue : (∫ z in U, (2 * t ^ 2)⁻¹) = (2 * t)⁻¹ := by
    change (∫ z in Ioo (0 : ℝ) t ×ˢ Ioo (0 : ℝ) 1, (2 * t ^ 2)⁻¹) = _
    rw [Measure.volume_eq_prod, setIntegral_prod _ hIc,
      constant_interval _ _ zero_le_one, one_mul, constant_interval _ _ ht.le]
    field_simp
  rw [← hvalue]
  apply le_trans (setIntegral_mono_on hIc (hI.mono_set hsub)
    (measurableSet_Ioo.prod measurableSet_Ioo) ?_)
    (setIntegral_mono_set hI (ae_of_all _ fun z => kernel_nonneg (by positivity) z.1)
      (ae_of_all _ fun _ hz => hsub hz))
  intro z hz
  apply inv_anti₀ (by positivity)
  have hzx : 0 < z.1 := hz.1.1
  have hzt : z.1 < t := hz.1.2
  nlinarith [(sq_lt_sq₀ hzx.le ht.le).2 hzt]

theorem OMA.solution : type_of% @OMA.S_mo_389962.main := by
  intro h
  have hopen : IsOpen domain := cusp_open.preimage
    ((continuous_apply 0).prodMk (continuous_apply 1))
  have hbound : Bornology.IsBounded domain := by
    apply (isCompact_Icc (a := (0 : Fin 2 → ℝ)) (b := 1)).isBounded.subset
    intro x hx
    have h := cusp_subset_square hx
    exact ⟨Fin.forall_fin_two.mpr ⟨h.1.1.le, h.2.1.le⟩,
      Fin.forall_fin_two.mpr ⟨h.1.2.le, h.2.2.le⟩⟩
  obtain ⟨a, b, δ, -, hb, hδ, hcmp⟩ :=
    h 2 1 (by decide) (by decide) 0 (fun _ => ![2, 0]) 1 0 domain hopen hbound domain_frontier
  let t := min (min (δ / 2) (1 / 2)) (1 / (4 * b))
  have hdiv : 0 < 4 * b := by positivity
  have ht : 0 < t := lt_min (lt_min (by linarith) (by norm_num)) (by positivity)
  have htδ : t < δ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have ht1 : t < 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  have ht2 : t ^ 2 < δ := by nlinarith [mul_pos ht (sub_pos.mpr ht1)]
  have hU : cube 2 = {x | (x 0, x 1) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1} := by
    ext x
    exact Fin.forall_fin_two
  have hupper := (hcmp (t ^ 2) (by positivity) ht2).2.2
  rw [hU, change_coordinates _ (measurableSet_Ioo.prod measurableSet_Ioo),
    show domain = {x | (x 0, x 1) ∈ cusp} from rfl,
    change_coordinates _ cusp_open.measurableSet] at hupper
  have hbnd := hupper.trans (mul_le_mul_of_nonneg_left
    (cusp_bound (r := t ^ 2) (by positivity)) hb.le)
  rw [mul_one] at hbnd
  have hlarge : b < (2 * t)⁻¹ := by
    rw [← one_div, lt_div_iff₀ (by positivity : 0 < 2 * t)]
    have hsmall : t ≤ 1 / (4 * b) := min_le_right _ _
    nlinarith [(le_div_iff₀ hdiv).mp hsmall]
  exact (not_lt_of_ge ((square_lower ht ht1).trans hbnd)) hlarge
