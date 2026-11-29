import OMAStatements.S_mo_349721
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_349721
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_349721.main := by
  intro a b c d _ _ p q e K δ _ hK hδ hp hq _ hmap hwidth g hg
  let h (x : ℝ) := g x / (p x - q x)
  have hm : ∀ᵐ x ∂intervalMeasure c d, x ∈ Ioo c d := ae_restrict_mem measurableSet_Ioo
  have hh : MemLp h 2 (intervalMeasure c d) := by
    have hmbl : AEStronglyMeasurable h (intervalMeasure c d) := (hg.aemeasurable.div (hp.sub hq).aemeasurable).aestronglyMeasurable
    apply hg.of_le_mul (c := δ⁻¹) hmbl
    filter_upwards [hm] with x hx
    have hlen : δ ≤ p x - q x := by linarith [(hwidth x hx).2.1]
    dsimp [h]
    rw [abs_div, abs_of_pos (hδ.trans_le hlen), div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hlen) (abs_nonneg _)
  have trans : MemLp (h ∘ e.symm) 2 (intervalMeasure a b) := by
    apply e.symm.memLp_map_measure_iff.mp
    rw [hmap]; exact hh.smul_measure hK
  letI : IsFiniteMeasure (intervalMeasure c d) := inferInstanceAs (IsFiniteMeasure (volume.restrict (Ioo c d)))
  refine ⟨fun z ↦ h (e.symm z.1), trans.comp_fst (intervalMeasure c d), ?_⟩
  filter_upwards [hm] with x hx
  have hw : 0 < p x - q x := by linarith [(hwidth x hx).2.1]
  simp [intervalIntegral.integral_const,h, hw.ne', smul_eq_mul, field]
