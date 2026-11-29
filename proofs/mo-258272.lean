import OMAStatements.S_mo_258272
import Mathlib

-- Beyond an upper bound for Y, the event {Y ≤ a} is everything, so its probability is 1,
-- which is at least the probability of any event.

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_258272.main := by
  intro Ω _ μ _ X Y _ _ _ _ _ hY _ _
  obtain ⟨C, hC⟩ := hY
  refine ⟨C, fun a ha => ?_⟩
  have h : {ω | Y ω ≤ a} = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    linarith [hC ω]
  rw [h, measure_univ]
  exact prob_le_one
