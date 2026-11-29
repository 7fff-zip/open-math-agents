import Mathlib

/-!
# Convex interaction energy

Source: https://mathoverflow.net/questions/163794 (C.C. Lau, CC BY-SA 3.0)

Question. Does anybody know examples of absolutely continuous probability measures `μ₀, μ₁` on
`ℝⁿ` with finite second moments such that
`d²/dt² ∫∫ |x - y|² dμ_t(x) dμ_t(y) < 0`, where `μ_t = (1 - t) μ₀ + t μ₁`?

`main` answers yes, with an example already in dimension `n = 1`.

Translation choices:
* `mix μ₀ μ₁ t` is the measure `(1 - t) μ₀ + t μ₁` (coefficients as `ENNReal.ofReal`, which is
  exact for `t ∈ [0, 1]`);
* `energy μ = ∫∫ |x - y|² dμ(x) dμ(y)`, integrated against the product measure `μ ⊗ μ`;
* absolutely continuous means `≪ volume` (Lebesgue measure); finite second moment means
  `x ↦ x²` is integrable;
* the second derivative (Mathlib's `deriv` applied twice to `t ↦ energy (mix μ₀ μ₁ t)`) is required
  to be negative at every `t` in the open interval `(0, 1)`.
-/

namespace OMA.S_mo_163794

open MeasureTheory

/-- The mixture `(1 - t) μ₀ + t μ₁`. -/
noncomputable def mix (μ₀ μ₁ : Measure ℝ) (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁

/-- The interaction energy `∫∫ |x - y|² dμ(x) dμ(y)`. -/
noncomputable def energy (μ : Measure ℝ) : ℝ :=
  ∫ p, (p.1 - p.2) ^ 2 ∂(μ.prod μ)

theorem main : ∃ μ₀ μ₁ : Measure ℝ,
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure μ₁ ∧
    μ₀ ≪ volume ∧ μ₁ ≪ volume ∧
    Integrable (fun x => x ^ 2) μ₀ ∧ Integrable (fun x => x ^ 2) μ₁ ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv (deriv (fun s => energy (mix μ₀ μ₁ s))) t < 0 := by
  sorry

end OMA.S_mo_163794
