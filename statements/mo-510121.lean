import Mathlib

open Set
open scoped NNReal

namespace OMA.S_mo_510121

def HasSegments (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : Icc (0 : ℝ) (dist x y) → X, Isometry γ ∧
    γ ⟨0, le_rfl, dist_nonneg⟩ = x ∧ γ ⟨dist x y, dist_nonneg, le_rfl⟩ = y

def FourPointHyperbolic (X : Type) [MetricSpace X] : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ ∀ a b c d : X,
    dist a b + dist c d ≤ max (dist a c + dist b d) (dist a d + dist b c) + δ

-- Source https://mathoverflow.net/questions/510121.
-- The stronger counterexample has a rough geodesic ray and no geodesic ray.
theorem main : ∃ (X : Type) (m : MetricSpace X), letI := m
    HasSegments X ∧ FourPointHyperbolic X ∧ ¬ ProperSpace X ∧
    (∃ f : ℝ≥0 → X, ∀ s t, |dist (f s) (f t) - dist s t| ≤ 2) ∧
    (∀ f : ℝ≥0 → X, ¬ Isometry f) := by sorry

end OMA.S_mo_510121
