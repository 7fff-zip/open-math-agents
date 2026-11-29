import Mathlib

/-!
# Compatibility of conditional distributions on a countable generator

Source: https://mathoverflow.net/questions/160658
Credit: @marcusbuffett

Use Polish presentations of the standard Borel spaces. Universal measurability means measurability after completion for every probability measure. The rectangle identity uses real probabilities.
-/

namespace OMA.S_mo_160658

open MeasureTheory

def Universal {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    (q : X → ProbabilityMeasure Y) : Prop :=
  letI : MeasurableSpace (ProbabilityMeasure Y) := borel _
  ∀ (ν : Measure X), IsProbabilityMeasure ν → AEMeasurable q ν

def Matches {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (q : X → ProbabilityMeasure Y) (S : Set X) : Prop :=
  ∀ B, MeasurableSet B → P.real (S ×ˢ B) =
    ∫ x in S, (q x).toMeasure.real B ∂P.map Prod.fst

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]
      [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [PolishSpace Y]
      (J : Set (X × ProbabilityMeasure Y)) (P : Measure (X × Y)) [IsProbabilityMeasure P]
      (A : ℕ → Set X), AnalyticSet J →
      MeasurableSpace.generateFrom (Set.range A) = ‹MeasurableSpace X› →
      (∀ k, ∃ q : X → ProbabilityMeasure Y, Universal q ∧
        (∀ x, (x, q x) ∈ J) ∧ Matches P q (A k)) →
      ∃ q : X → ProbabilityMeasure Y, Universal q ∧
        (∀ x, (x, q x) ∈ J) ∧ ∀ S, MeasurableSet S → Matches P q S := by sorry

end OMA.S_mo_160658
