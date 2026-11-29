import OMAStatements.S_mo_469269
import Mathlib

open MeasureTheory OMA.S_mo_469269

theorem OMA.solution : type_of% @OMA.S_mo_469269.main := by
  intro d _ μ _ _ k _
  exact iSup_le fun ψ ↦ lintegral_mono fun φ ↦ le_iSup (fun χ : Test d ↦ moment k χ φ) ψ
