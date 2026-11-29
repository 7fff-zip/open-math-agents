import Mathlib

/-!
# Can it be proved that $f$ is integrable?

Source: https://mathoverflow.net/questions/290928
Credit: @Aryan-Poonacha

The final question concerns the integrand in the displayed integral from t₀ to t.
Its value at the upper endpoint does not affect interval integrability.
-/

namespace OMA.S_mo_290928

theorem main : ∀ (x : ℝ → ℝ), Differentiable ℝ x → ∀ t₀ t : ℝ, t₀ ≤ t →
    ∀ α : ℝ, 0 < α → α < 1 →
    IntervalIntegrable (fun τ => (x t - x τ) ^ 2 / (t - τ) ^ (α + 1))
      MeasureTheory.volume t₀ t := by
  sorry

end OMA.S_mo_290928
