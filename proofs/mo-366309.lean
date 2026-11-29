import OMAStatements.S_mo_366309
import Mathlib

open UniformSpace Topology OMA.S_mo_366309
open scoped NNReal

private theorem metricCriterion (X : Type) [MetricSpace X] (d : ℕ) (L K : ℝ≥0) :
    (∃ f : X → E d, DenseRange f ∧ LipschitzWith L f ∧ AntilipschitzWith K f) ↔
    CompleteModel X d L K := by
  constructor
  · rintro ⟨f,hd,hl,ha⟩
    let F := Completion.extension f
    have hL : LipschitzWith L F := hl.completion_extension
    have hcoe (x : X) : F x = f x := Completion.extension_coe hl.uniformContinuous x
    have hK : AntilipschitzWith K F := AntilipschitzWith.of_le_mul_dist fun x y ↦
      Completion.induction_on₂ x y (isClosed_le (by fun_prop) (by fun_prop (disch := exact hL.continuous)))
        (fun a b ↦ by simpa only [Completion.dist_eq, hcoe] using ha.le_mul_dist a b)
    have dense : DenseRange F := DenseRange.of_comp (g := ((↑) : X → Completion X)) (by
      simpa only [Function.comp_def, hcoe] using hd)
    have surj : Function.Surjective F := Set.range_eq_univ.mp (by
      simpa only [(hK.isClosed_range hL.uniformContinuous).closure_eq] using dense.closure_range)
    exact ⟨F, ⟨hK.injective,surj⟩, hL, hK⟩
  · rintro ⟨F,⟨_,hs⟩,hl,ha⟩
    exact ⟨F ∘ ((↑) : X → Completion X), hs.denseRange.comp Completion.denseRange_coe hl.continuous,
      by simpa using hl.comp Completion.coe_isometry.lipschitz,
      by simpa using ha.comp Completion.coe_isometry.antilipschitz⟩

theorem OMA.solution : type_of% @OMA.S_mo_366309.main := by
  intro d _ X inst
  refine ⟨metricCriterion X d, ?_⟩
  constructor
  · rintro ⟨f,hd,he⟩
    refine ⟨Set.range f, inferInstance, ⟨he.toHomeomorph⟩, (metricCriterion _ d 1 1).mp ?_⟩
    exact ⟨Subtype.val, by simpa only [DenseRange, Subtype.range_coe] using hd,
      isometry_subtype_coe.lipschitz, isometry_subtype_coe.antilipschitz⟩
  · rintro ⟨Y,m,⟨e⟩,h⟩
    let _ := m
    obtain ⟨f,hd,hl,ha⟩ := (metricCriterion Y d 1 1).mpr h
    exact ⟨f ∘ e, hd.comp e.surjective.denseRange hl.continuous,
      (ha.isEmbedding hl.continuous).comp e.isEmbedding⟩
