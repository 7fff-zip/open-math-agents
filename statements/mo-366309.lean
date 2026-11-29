import Mathlib

/-!
MathOverflow 366309. Dense embeddings into Euclidean space.
https://mathoverflow.net/questions/366309
Credit: @marcusbuffett

The bi-Lipschitz criterion uses the given metric and preserves both
Lipschitz constants upon completion. For a topological embedding the
criterion is existence of a compatible metric with Euclidean completion
isometrically. The homeomorphic space Y represents that choice of metric.
-/
namespace OMA.S_mo_366309
open UniformSpace Topology
open scoped NNReal
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def CompleteModel (X : Type) [MetricSpace X] (d : ℕ) (L K : ℝ≥0) : Prop :=
  ∃ F : Completion X → E d, Function.Bijective F ∧ LipschitzWith L F ∧ AntilipschitzWith K F

theorem main : ∀ (d : ℕ), 0 < d → ∀ (X : Type) [MetricSpace X],
    (∀ L K : ℝ≥0, (∃ f : X → E d, DenseRange f ∧ LipschitzWith L f ∧ AntilipschitzWith K f)
      ↔ CompleteModel X d L K) ∧
    ((∃ f : X → E d, DenseRange f ∧ IsEmbedding f) ↔
      ∃ (Y : Type) (m : MetricSpace Y), letI := m
        Nonempty (X ≃ₜ Y) ∧ CompleteModel Y d 1 1) := by sorry
end OMA.S_mo_366309
