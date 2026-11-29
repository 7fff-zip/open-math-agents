import OMAStatements.S_mo_297517
import Mathlib

open OMA.S_mo_297517

theorem OMA.solution : type_of% @OMA.S_mo_297517.main := by
  classical
  intro X Y _ _ _ _ f hf ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) ε hε
  obtain ⟨C,hC⟩ := Metric.isBounded_range_iff.mp (isCompact_range hf).isBounded
  let balls := {S : Set X // S.Nonempty}
  let B (x : X) : balls := ⟨Metric.ball x δ,x,Metric.mem_ball_self hδ⟩
  let center (b : balls) : X := b.property.choose
  let g (x : X) := f (center (B x))
  let K : NNReal := ⟨max C 0 / δ, div_nonneg (le_max_right _ _) hδ.le⟩
  refine ⟨g,K,LipschitzWith.of_dist_le_mul ?_,?_⟩
  · intro x y
    by_cases h : dist x y < δ
    · have eq : B y = B x := Subtype.ext (IsUltrametricDist.ball_eq_of_mem h)
      have he : g y = g x := congrArg (fun b => f (center b)) eq
      rw [he,dist_self]
      positivity
    · calc
        _ ≤ C := hC _ _
        _ ≤ max C 0 := le_max_left _ _
        _ = (K : ℝ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_left (le_of_not_gt h) K.property
  · intro x
    exact hu (Metric.mem_ball.mp (show center (B x) ∈ Metric.ball x δ from (B x).property.choose_spec))
