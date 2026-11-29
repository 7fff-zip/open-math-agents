import Mathlib

/-!
# Bounded gradients and convergence of gradients

Source: https://mathoverflow.net/questions/419622

Question (MathOverflow 419622). If `Φ_ε` is bounded in `L^∞(ℝ^{2d})` and `∇Φ_ε` is bounded in
`L^∞(ℝ^{2d})`, is it true that `∇Φ_ε → ∇Φ`, where `Φ` is the limit of `Φ_ε` as `ε → 0` (in the
weak sense)?

`main` states the asker's claim: under these bounds, if `Φ_ε → Φ` then `∇Φ_ε → ∇Φ`.

Translation choices:
* `ℝ^{2d}` is `EuclideanSpace ℝ (Fin (2 * d))` with `d ≥ 1`; the family is indexed by
  `ε ∈ (0, 1]` and `ε → 0` is the filter `𝓝[>] 0`.
* The functions are taken differentiable (a strengthening of the hypotheses), and the gradient is
  the Fréchet derivative `fderiv ℝ (Φ ε) x`. The `L^∞` bounds are uniform pointwise bounds on
  `|Φ ε x|` and on `‖fderiv ℝ (Φ ε) x‖`.
* `Φ_ε → Φ` is assumed pointwise at every point. Together with the uniform bound this implies
  weak-* convergence in `L^∞` (by dominated convergence), so this hypothesis is at least as strong
  as the question's "in the weak sense".
* `∇Φ_ε → ∇Φ` is read as pointwise convergence of the gradients at every point.
-/

namespace OMA.S_mo_419622

open Filter Topology

/-- The asker's claim: bounded `Φ_ε` with bounded gradients converging to `Φ` have gradients
converging to `∇Φ`. -/
theorem main : ∀ (d : ℕ), 1 ≤ d →
    ∀ (Φ : ℝ → EuclideanSpace ℝ (Fin (2 * d)) → ℝ) (Φ₀ : EuclideanSpace ℝ (Fin (2 * d)) → ℝ),
    (∀ ε ∈ Set.Ioc (0 : ℝ) 1, Differentiable ℝ (Φ ε)) → Differentiable ℝ Φ₀ →
    (∃ C : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x, |Φ ε x| ≤ C) →
    (∃ C : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x, ‖fderiv ℝ (Φ ε) x‖ ≤ C) →
    (∀ x, Tendsto (fun ε => Φ ε x) (𝓝[>] 0) (𝓝 (Φ₀ x))) →
    ∀ x, Tendsto (fun ε => fderiv ℝ (Φ ε) x) (𝓝[>] 0) (𝓝 (fderiv ℝ Φ₀ x)) := by
  sorry

end OMA.S_mo_419622
