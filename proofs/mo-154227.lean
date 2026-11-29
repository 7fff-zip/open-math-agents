import OMAStatements.S_mo_154227
import Mathlib

open OMA.S_mo_154227

theorem OMA.solution : type_of% @OMA.S_mo_154227.main := by
  intro n M
  refine ⟨?_, ?_, ?_, M.toLinearMap.card_support_singularValues, ?_⟩
  · intro x t h
    rw [h.deriv]
    exact M.le_opNorm _
  · exact fun b hb h => M.opNorm_le_bound hb h
  · intro v
    change _ ↔ M v = 0
    constructor
    · intro h
      exact (h 0).unique (hasDerivAt_const (0 : ℝ) v)
    · intro h t
      rw [h]
      exact hasDerivAt_const t v
  · rw [M.toLinearMap.card_support_singularValues, M.toLinearMap.finrank_range_add_finrank_ker]
    exact finrank_euclideanSpace_fin
