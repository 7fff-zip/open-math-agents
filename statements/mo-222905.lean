import Mathlib

open MeasureTheory
open scoped BigOperators

/-!
# The expectation gap for a random shortest path

Source: https://mathoverflow.net/questions/222905
Credit: @marcusbuffett

The two distances are the expected shortest-path length and the shortest
expected path length. Their nonnegative gap is bounded by the sum of the
mean absolute deviations of the individual path lengths. The gap is zero
exactly when a single path is shortest almost surely.

The statement uses the finite family of path costs directly. For a finite
graph with geometrically distributed edge weights, positive weights allow
both minima to be taken over simple paths, and their lengths are integrable.
The result also permits dependent weights and other integrable path costs.
-/

namespace OMA.S_mo_222905

noncomputable def minimumCost {I : Type} [Fintype I] [Nonempty I] (costs : I → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty costs

theorem main : ∀ (Ω I : Type) [MeasurableSpace Ω] [Fintype I] [Nonempty I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (cost : I → Ω → ℝ),
    (∀ i, Integrable (cost i) μ) →
    let expected := fun i => ∫ ω, cost i ω ∂μ
    let realized := fun ω => minimumCost (fun i => cost i ω)
    let d₁ := ∫ ω, realized ω ∂μ
    let d₂ := minimumCost expected
    0 ≤ d₂ - d₁ ∧
      d₂ - d₁ ≤ ∑ i, ∫ ω, |cost i ω - expected i| ∂μ ∧
      (d₁ = d₂ ↔ ∃ i, cost i =ᵐ[μ] realized) := by
  sorry

end OMA.S_mo_222905
