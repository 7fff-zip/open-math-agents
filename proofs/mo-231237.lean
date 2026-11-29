import OMAStatements.S_mo_231237
import Mathlib
open MeasureTheory Filter Set Topology
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231237.main) := by
  intro h
  let μ : Measure ℝ := Measure.map (fun q : ℚ => (q : ℝ)) Measure.count
  have e : MeasurableEmbedding (fun q : ℚ => (q : ℝ)) :=
    ⟨Rat.cast_injective, measurable_of_countable _, fun s _ => (s.to_countable.image _).measurableSet⟩
  have : SigmaFinite μ := e.sigmaFinite_map
  have top (x t : ℝ) (ht : 0 < t) : μ (Ico x (x + t)) = ∞ := by
    obtain ⟨q, hq⟩ := exists_rat_btwn (show x < x + t by linarith)
    rw [Measure.map_apply e.measurable measurableSet_Ico]
    exact Measure.count_apply_infinite (infinite_of_mem_nhds q
      (Rat.continuous_coe_real.continuousAt.preimage_mem_nhds (Ico_mem_nhds hq.1 hq.2)))
  have : NeZero μ := ⟨fun h0 => by simpa [h0] using top 0 1 one_pos⟩
  obtain ⟨x, hx, hd⟩ := ((h μ μ inferInstance inferInstance .rfl).and (Measure.rnDeriv_self μ)).exists
  have := tendsto_nhds_unique hx (tendsto_const_nhds.congr' (f₁ := fun _ => (0 : ℝ≥0∞)) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [top x t ht]))
  simp [hd] at this
