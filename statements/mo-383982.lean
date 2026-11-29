import Mathlib

/-!
# Wasserstein convergence need not control total variation after an integral operator

Source: https://mathoverflow.net/questions/383982
-/

open MeasureTheory Set Function
open scoped ENNReal ContDiff

namespace OMA.S_mo_383982

noncomputable def densityOutput (K : ℝ → ℝ → ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y, K x y ∂μ

noncomputable def wassersteinOne (μ ν : Measure ℝ) : ℝ≥0∞ :=
  ⨅ π : {π : Measure (ℝ × ℝ) // π.map Prod.fst = μ ∧ π.map Prod.snd = ν},
    ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂π.val

/-- A bounded Borel probability density kernel can separate a point mass
from smooth mollifications of arbitrarily small radius. The Wasserstein
distance is at most that radius, and the event of probability one versus
zero witnesses total variation distance one. -/
theorem main :
    ∃ K : ℝ → ℝ → ℝ, Measurable (uncurry K) ∧
      (∀ x y, K x y ∈ Icc 0 1) ∧ (∀ y, (∫ x, K x y) = 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ φ : ℝ → ℝ,
        ContDiff ℝ ∞ φ ∧ (∀ x, 0 ≤ φ x) ∧ (∫ x, φ x) = 1 ∧
        Function.support φ ⊆ Metric.ball 0 ε ∧
        let ν := volume.withDensity (fun x => ENNReal.ofReal (φ x))
        IsProbabilityMeasure ν ∧ wassersteinOne (Measure.dirac 0) ν ≤ ENNReal.ofReal ε ∧
          ∃ A : Set ℝ, MeasurableSet A ∧
            (∫ x in A, densityOutput K (Measure.dirac 0) x) = 1 ∧
            (∫ x in A, densityOutput K ν x) = 0 := by
  sorry

end OMA.S_mo_383982
