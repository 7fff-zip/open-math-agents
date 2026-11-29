import Mathlib

namespace OMA.S_mo_315664

open Set MeasureTheory Metric
open scoped ENNReal

def FiniteIntervals (s : Set ℝ) : Prop :=
  ∃ t : Finset (ℝ × ℝ), s = ⋃ p ∈ t, Ioo p.1 p.2

def Differentiates (family : Set ℝ → Prop) : Prop :=
  ∀ f : ℝ → ℝ, Integrable f →
    ∀ᵐ x ∂volume, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ s : Set ℝ, family s → x ∈ s → s ⊆ ball x δ → 0 < volume s →
        |(∫ y in s, f y) / volume.real s - f x| < ε

theorem main :
    ¬ Differentiates FiniteIntervals ∧
    ¬ Differentiates (fun s => Bornology.IsBounded s ∧ MeasurableSet s) ∧
    ¬ Differentiates (fun s => Bornology.IsBounded s ∧ NullMeasurableSet s volume) := by
  sorry

end OMA.S_mo_315664
