import OMAReductions.R_Kakeya_kakeya_3d_R1

/-! The unit sphere of `ℝ³` has positive `2`-dimensional Hausdorff measure (it projects onto
a square of the plane by a `1`-Lipschitz map), so countable subadditivity over base radii
gives a radius with a positive-measure set of directions. -/

namespace OMA.KakeyaH1

open MeasureTheory Metric

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Projection to the first two coordinates, with the sup metric on the target. -/
noncomputable def proj (v : E3) : Fin 2 → ℝ := fun i => v (Fin.castSucc i)

lemma proj_lip : LipschitzWith 1 proj := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have := PiLp.norm_apply_le (u - v) (Fin.castSucc i)
  simpa [proj] using this

lemma square_sub : Set.Icc (fun _ : Fin 2 => (-1 / 2 : ℝ)) (fun _ => 1 / 2) ⊆
    proj '' {v : E3 | ‖v‖ = 1} := by
  intro x hx
  have h0 : -1 / 2 ≤ x 0 ∧ x 0 ≤ 1 / 2 := ⟨hx.1 0, hx.2 0⟩
  have h1 : -1 / 2 ≤ x 1 ∧ x 1 ≤ 1 / 2 := ⟨hx.1 1, hx.2 1⟩
  have hpos : 0 ≤ 1 - x 0 ^ 2 - x 1 ^ 2 := by nlinarith
  refine ⟨!₂[x 0, x 1, Real.sqrt (1 - x 0 ^ 2 - x 1 ^ 2)], ?_, ?_⟩
  · show ‖_‖ = 1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp [Real.sq_sqrt hpos]
  · funext i
    fin_cases i <;> rfl

lemma sphere_pos : 0 < μH[2] {v : E3 | ‖v‖ = 1} := by
  have hvol : 0 < (μH[2] : Measure (Fin 2 → ℝ))
      (Set.Icc (fun _ : Fin 2 => (-1 / 2 : ℝ)) (fun _ => 1 / 2)) := by
    rw [show (2 : ℝ) = (Fintype.card (Fin 2) : ℝ) by simp, hausdorffMeasure_pi_real,
      Real.volume_Icc_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by norm_num)) 2
  have himg := proj_lip.hausdorffMeasure_image_le (d := 2) (by norm_num) {v : E3 | ‖v‖ = 1}
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at himg
  exact lt_of_lt_of_le hvol ((measure_mono square_sub).trans himg)

end OMA.KakeyaH1

open OMA.KakeyaH1 in
theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R1.H1 := by
  intro S hS
  by_contra hcon
  push Not at hcon
  have hnull : ∀ R : ℕ, MeasureTheory.Measure.hausdorffMeasure (2 : ℝ)
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧ ∃ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        affineSegment ℝ a (a + v) ⊆ S} = 0 := fun R => le_antisymm (hcon R) bot_le
  have hcover : {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1} ⊆ ⋃ R : ℕ,
      {v : EuclideanSpace ℝ (Fin 3) | ‖v‖ = 1 ∧ ∃ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R : ℝ),
        affineSegment ℝ a (a + v) ⊆ S} := by
    intro v hv
    obtain ⟨a, ha⟩ := hS v hv
    obtain ⟨R, hR⟩ := exists_nat_ge ‖a‖
    exact Set.mem_iUnion.mpr ⟨R, hv, a, by simpa [Metric.mem_closedBall, dist_zero_right] using hR, ha⟩
  have h0 := MeasureTheory.measure_mono_null hcover (MeasureTheory.measure_iUnion_null hnull)
  exact (ne_of_gt sphere_pos) h0
