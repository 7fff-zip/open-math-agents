import Mathlib

namespace OMA.S_mo_201596

/-- Weighted Poincare inequality on the circle: if `f` is a positive `2π`-periodic `C¹` weight
    orthogonal to `cos` and `sin` on `[0, 2π]`, then every `2π`-periodic `C¹` function `φ`
    with `∫ θ in 0..2π, f θ * φ θ = 0` satisfies
    `∫ θ in 0..2π, φ θ ^ 2 ≤ ∫ θ in 0..2π, (deriv φ θ) ^ 2`. -/
theorem main :
    ∀ (f φ : ℝ → ℝ),
      ContDiff ℝ 1 f →
      Function.Periodic f (2 * Real.pi) →
      (∀ θ : ℝ, 0 < f θ) →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.cos θ) = 0 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * Real.sin θ) = 0 →
      ContDiff ℝ 1 φ →
      Function.Periodic φ (2 * Real.pi) →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * φ θ) = 0 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (φ θ) ^ 2) ≤
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (deriv φ θ) ^ 2) := by
  sorry

end OMA.S_mo_201596
