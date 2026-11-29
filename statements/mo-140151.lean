import Mathlib

/-!
# MathOverflow 140151: conjectured bound on Kummer's confluent hypergeometric function

Source: https://mathoverflow.net/questions/140151
Credit: Sudharsan Rajendiran

The asker conjectures that for real `a > 0` and `z ≥ 0`,
`₁F₁(-a; 1+a; -z) · a z^(-a) γ(a, z) ≤ 1`, where `γ(a, z) = ∫_0^z t^(a-1) e^(-t) dt` is the
lower incomplete gamma function. (Equivalently, since `a z^(-a) γ(a, z) = ₁F₁(a; 1+a; -z)`,
`₁F₁(-a; 1+a; -z) ₁F₁(a; 1+a; -z) ≤ 1`.)

Conventions: `₁F₁(α; β; x) = ∑_{n ≥ 0} (α)_n / (β)_n · x^n / n!` with the rising factorial
`(α)_n = (ascPochhammer ℝ n).eval α`; the series converges absolutely for `β = 1 + a > 0`.
`z^(-a)` is `Real.rpow`; at `z = 0` the Lean junk value makes the left side `0`, so the case
`z = 0` (where the true value is `1`) is harmless. The bound was checked numerically.
-/

namespace OMA.S_mo_140151

/-- Kummer's function `₁F₁(α; β; x) = ∑ (α)_n / (β)_n · x^n / n!`. -/
noncomputable def hyp1F1 (α β x : ℝ) : ℝ :=
  ∑' n : ℕ, (ascPochhammer ℝ n).eval α / (ascPochhammer ℝ n).eval β * x ^ n / (n.factorial : ℝ)

/-- The lower incomplete gamma function `γ(a, z) = ∫_0^z t^(a-1) e^(-t) dt`. -/
noncomputable def lowerGamma (a z : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..z, t ^ (a - 1) * Real.exp (-t)

theorem main :
    ∀ a z : ℝ, 0 < a → 0 ≤ z →
      hyp1F1 (-a) (1 + a) (-z) * (a * z ^ (-a) * lowerGamma a z) ≤ 1 := by
  sorry

end OMA.S_mo_140151
