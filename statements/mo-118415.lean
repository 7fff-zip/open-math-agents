import Mathlib

/-!
# Small-ball bound for the expected squared distance to a sample span

For any radius r, the expected squared residual is at most r² plus a second moment weighted by the nth power of the mass outside the ball about the test point. The product measure represents the independent training samples. One may take the infimum of these bounds over r.

Source: https://mathoverflow.net/questions/118415
Credit: @marcusbuffett
-/

namespace OMA.S_mo_118415

open MeasureTheory
open scoped ENNReal

noncomputable def residual {d n : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (s : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ⨅ c : Fin n → ℝ, edist x (∑ i, c i • s i) ^ 2

theorem main : ∀ (d n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (r : ℝ≥0∞),
    (∫⁻ x, ∫⁻ s, residual x s ∂(Measure.pi (fun _ : Fin n => μ)) ∂μ) ≤
      r^2 + ∫⁻ x, (edist x 0)^2 * μ (Metric.eball x r)ᶜ ^ n ∂μ := by sorry

end OMA.S_mo_118415
