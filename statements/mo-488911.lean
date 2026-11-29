import Mathlib

/-!
Source: https://mathoverflow.net/questions/488911

Haar measure is normalized to a probability measure. Topological transitivity
is stated using forward iterates and intersections of nonempty open sets.
-/

open Function Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_488911

/-- Forward topological transitivity. -/
def TopologicallyTransitive {G : Type*} [TopologicalSpace G] (f : G → G) : Prop :=
  ∀ U V : Set G, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V

theorem main :
    ∀ (G : Type*) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G]
      [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [IsProbabilityMeasure μ] (f : G →* G), Continuous f → Surjective f →
      (Ergodic f μ ↔ TopologicallyTransitive f) := by sorry

end OMA.S_mo_488911
