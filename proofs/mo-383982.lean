import OMAStatements.S_mo_383982

open MeasureTheory Set Function OMA.S_mo_383982
open scoped ENNReal ContDiff

namespace OMA

private theorem intervalMass (a b : ℝ) (h : b - a = 1) :
    (∫ x, (Icc a b).indicator (fun _ => (1 : ℝ)) x) = 1 := by
  rw [integral_indicator measurableSet_Icc]
  simp [Measure.real, Real.volume_Icc, h]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_383982.main := by
  classical
  let A := Icc (0 : ℝ) 1
  let B := Icc (2 : ℝ) 3
  let L : ℝ → ℝ := A.indicator (fun _ => 1)
  let R : ℝ → ℝ := B.indicator (fun _ => 1)
  let K (x y : ℝ) : ℝ := if y = 0 then L x else R x
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have hL : Measurable L := measurable_const.indicator hA
  have hR : Measurable R := measurable_const.indicator hB
  have hK : Measurable (uncurry K) := by
    apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    · exact hL.comp measurable_fst
    · exact hR.comp measurable_fst
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · intro x y
    have hb (S : Set ℝ) : S.indicator (fun _ => (1 : ℝ)) x ∈ Icc 0 1 := by
      by_cases hx : x ∈ S <;> simp [hx]
    by_cases hy : y = 0
    · simpa only [K, if_pos hy] using hb A
    · simpa only [K, if_neg hy] using hb B
  · intro y
    by_cases h : y = 0
    · simp_rw [K, if_pos h]
      exact intervalMass 0 1 (by norm_num)
    · simp_rw [K, if_neg h]
      exact intervalMass 2 3 (by norm_num)
  intro ε hε
  let bump : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, by linarith⟩
  let φ := bump.normed (volume : Measure ℝ)
  have hm : Measurable (fun x => ENNReal.ofReal (φ x)) :=
    bump.continuous_normed.measurable.ennreal_ofReal
  have hφ : (∫ x, φ x) = 1 := bump.integral_normed
  have hs : Function.support φ = Metric.ball 0 ε := bump.support_normed_eq
  let ν := volume.withDensity (fun x => ENNReal.ofReal (φ x))
  have hp : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal bump.integrable_normed
        (ae_of_all _ bump.nonneg_normed), hφ, ENNReal.ofReal_one]
  refine ⟨φ, bump.contDiff_normed, bump.nonneg_normed, hφ, hs.le, hp, ?_, ?_⟩
  · let pair (y : ℝ) := ((0 : ℝ), y)
    have hf : Measurable pair := measurable_const.prodMk measurable_id
    let π := ν.map pair
    have hfst : π.map Prod.fst = Measure.dirac 0 := by
      change (ν.map pair).map Prod.fst = _
      rw [Measure.map_map measurable_fst hf]
      simp [pair, Function.comp_def, Measure.map_const]
    have hsnd : π.map Prod.snd = ν := by
      change (ν.map pair).map Prod.snd = _
      rw [Measure.map_map measurable_snd hf]
      exact Measure.map_id
    unfold wassersteinOne
    apply le_trans (iInf_le _ ⟨π, hfst, hsnd⟩)
    change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (dist p.1 p.2) ∂ν.map pair) ≤ _
    rw [lintegral_map (by fun_prop) hf]
    have hsmall : ∀ᵐ y ∂ν, dist (0 : ℝ) y ≤ ε := by
      apply (ae_withDensity_iff hm).mpr
      refine ae_of_all _ fun y hy => ?_
      have hmem : y ∈ Function.support φ := fun hz => hy (by simp [hz])
      rw [hs, Metric.mem_ball] at hmem
      simpa [dist_comm] using hmem.le
    refine (lintegral_mono_ae ?_).trans_eq (by simp : (∫⁻ _y, ENNReal.ofReal ε ∂ν) = _)
    filter_upwards [hsmall] with y hy
    exact ENNReal.ofReal_le_ofReal hy
  · have hzero : ν {0} = 0 :=
      withDensity_absolutelyContinuous _ _ (measure_singleton 0)
    have hne : ∀ᵐ y ∂ν, y ≠ 0 := by simpa [ae_iff] using hzero
    have hδ : densityOutput K (Measure.dirac 0) = L := by
      funext x
      simp [densityOutput, K]
    have hν : densityOutput K ν = R := by
      funext x
      rw [densityOutput]
      calc
        _ = ∫ _y, R x ∂ν := by
          apply integral_congr_ae
          filter_upwards [hne] with y hy
          exact if_neg hy
        _ = _ := by simp
    refine ⟨A, hA, ?_, ?_⟩
    · rw [hδ, setIntegral_congr_fun hA (g := fun _ => 1)]
      · simp [A, Measure.real, Real.volume_Icc]
      · intro x hx
        exact indicator_of_mem hx _
    · rw [hν, setIntegral_congr_fun hA (g := fun _ => 0)]
      · simp
      · intro x hx
        have hxB : x ∉ B := by
          intro hx'
          exact (by linarith [hx.2, hx'.1] : False)
        exact indicator_of_notMem hxB _
