import Mathlib

/-!
# MathOverflow 125867: concavity of a ratio of Kullback-Leibler divergences

Source: https://mathoverflow.net/questions/125867
Credit: Sudharsan Rajendiran

For `0 ≤ r ≤ 1` and `0 < p < 1` let `D(r ‖ p) = r log (r/p) + (1-r) log ((1-r)/(1-p))` be the
Kullback-Leibler divergence between Bernoulli distributions. Fix `0 < θ₀, θ₁ < 1` and `p`, and let
`η(r) = D(r θ₁ + (1-r) θ₀ ‖ p θ₁ + (1-p) θ₀) / D(r ‖ p)`, made continuous at `r = p`. Based on
plots, the asker expects (and asks for a proof) that `η` is concave in `r`; we state this.

Conventions: everything is real-valued; `0 log 0 = 0` holds automatically since `Real.log 0 = 0`.
The continuous extension at `r = p` is encoded by quantifying over every function `η` on `ℝ`
that agrees with the ratio on `[0, 1] ∖ {p}` and is continuous at `p` (within `[0, 1]`);
concavity is `ConcaveOn ℝ (Set.Icc 0 1) η`.
-/

namespace OMA.S_mo_125867

/-- The Bernoulli Kullback-Leibler divergence `D(r ‖ p)`. -/
noncomputable def D (r p : ℝ) : ℝ :=
  r * Real.log (r / p) + (1 - r) * Real.log ((1 - r) / (1 - p))

/-- The ratio `D(r θ₁ + (1-r) θ₀ ‖ p θ₁ + (1-p) θ₀) / D(r ‖ p)`. -/
noncomputable def ratio (θ₀ θ₁ p r : ℝ) : ℝ :=
  D (r * θ₁ + (1 - r) * θ₀) (p * θ₁ + (1 - p) * θ₀) / D r p

theorem main :
    ∀ (θ₀ θ₁ p : ℝ) (η : ℝ → ℝ), 0 < θ₀ → θ₀ < 1 → 0 < θ₁ → θ₁ < 1 → 0 < p → p < 1 →
      (∀ r ∈ Set.Icc (0 : ℝ) 1, r ≠ p → η r = ratio θ₀ θ₁ p r) →
      ContinuousWithinAt η (Set.Icc 0 1) p →
      ConcaveOn ℝ (Set.Icc 0 1) η := by
  sorry

end OMA.S_mo_125867
