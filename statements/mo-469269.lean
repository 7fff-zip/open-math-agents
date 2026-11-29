import Mathlib

/-!
MathOverflow 469269. A maximal-type inequality for measures on the L² unit sphere.
https://mathoverflow.net/questions/469269
Credit: @marcusbuffett

The inequality as displayed holds with C_k = 1. We use nonnegative
extended integrals, so the supremum can be infinite. The measure is
restricted to the sphere in each integral.
-/
namespace OMA.S_mo_469269
open MeasureTheory
open scoped ENNReal FourierTransform
noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Signal (d : ℕ) := Lp (α := Space d) ℂ 2
local instance (d : ℕ) : MeasurableSpace (Signal d) := borel (Signal d)
abbrev Test (d : ℕ) := {ψ : Lp (α := Space d) ℂ ∞ // ‖ψ‖ = 1}

noncomputable def moment {d : ℕ} (k : ℕ) (ψ : Test d) (φ : Signal d) : ℝ≥0∞ :=
  ‖∫ x : Space d, ψ.val x * (Lp.fourierTransformₗᵢ (Space d) ℂ φ) x‖ₑ ^ (2*k)

theorem main : ∀ d : ℕ, 1 ≤ d → ∀ (μ : Measure (Signal d)) [IsProbabilityMeasure μ],
    (∀ᵐ φ ∂μ, ‖φ‖ = 1) → ∀ k : ℕ, 1 ≤ k →
    (⨆ ψ : Test d, ∫⁻ φ in {φ : Signal d | ‖φ‖ = 1}, moment k ψ φ ∂μ) ≤
    ∫⁻ φ in {φ : Signal d | ‖φ‖ = 1}, (⨆ ψ : Test d, moment k ψ φ) ∂μ := by sorry
end
end OMA.S_mo_469269
