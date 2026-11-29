import OMAStatements.S_mo_362279
import Mathlib

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362279.main) := by
  intro hyp
  let E := Fin 1 → ℝ
  obtain ⟨h, hpos, hint, hs⟩ := hyp 1 (fun _ => (0 : E)) contDiff_const
  have hl (x : E) : h 0 ≤ h x := by
    have hu : |h 0| / h x ≤ 1 := hs.1 ⟨x, rfl⟩
    rwa [abs_of_pos (hpos 0), div_le_one (hpos x)] at hu
  have hc : Integrable (fun _ : E => h 0) volume := hint.mono' aestronglyMeasurable_const
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_pos (hpos 0)] using hl x)
  haveI := (integrable_const_iff_isFiniteMeasure (hpos 0).ne').mp hc
  have hf := measure_lt_top (volume : Measure E) Set.univ
  change (volume : Measure (Fin 1 → ℝ)) Set.univ < ⊤ at hf
  simpa [volume_pi, Measure.pi_univ, Fin.prod_univ_one, Real.volume_univ] using hf
