import Mathlib

/-! MathOverflow 54048, Alex R. For the stated class M(C), determine
both when the measure is unique and exactly which event probabilities
are uniquely determined. This applies also when C contains an independent
partner for every positive-probability event under a particular measure. -/
namespace OMA.S_mo_54048
open MeasureTheory

def feasible {Ω : Type*} [MeasurableSpace Ω] (C : Set (Set Ω × Set Ω)) (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ p ∈ C, μ (p.1 ∩ p.2) = μ p.1 * μ p.2

theorem main : ∀ (Ω : Type*) [MeasurableSpace Ω] (C : Set (Set Ω × Set Ω)),
    (∀ p ∈ C, MeasurableSet p.1 ∧ MeasurableSet p.2) →
    ((∃! μ : Measure Ω, feasible C μ) ↔
      Nonempty Ω ∧ ∀ A : Set Ω, MeasurableSet A → A = ∅ ∨ A = Set.univ) ∧
    (∀ A : Set Ω, MeasurableSet A →
      ((∀ μ ν : Measure Ω, feasible C μ → feasible C ν → μ A = ν A) ↔
        A = ∅ ∨ A = Set.univ)) := by sorry

end OMA.S_mo_54048
