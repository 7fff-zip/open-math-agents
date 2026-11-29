import Mathlib

/-!
# OEIS A194558: integrality of the coefficients of exp(Sum G_n(x)^n/n)

Source: https://oeis.org/A194558
Credit: Sudharsan Rajendiran

Let `G_n(x)` be the power series with `G_n(x) = x + x * G_n(x)^n` (for `n ≥ 1`), and let
`A(x) = exp( Sum_{n≥1} G_n(x)^n / n )`. A194558 is defined by `A(x) = Sum_n a(n) x^n / floor(n/2)!`
(offset 0, `a(0) = 1`). The entry conjectures that the sequence consists entirely of integers.

Conventions: we work over `ℚ`. The equation `G = X + X * G^n` has a unique power-series solution
(its constant term is forced to be 0 and each coefficient is determined by lower ones), so we
quantify over any family `G` satisfying it for all `n ≥ 1`. Since `G_n(x)^n` has order at least
`n`, the coefficient of `x^m` in `Sum_{n≥1} G_n(x)^n/n` is the finite sum over `1 ≤ n ≤ m`. The
exponential is `PowerSeries.subst L (PowerSeries.exp ℚ)` (`L` has constant coefficient 0), and
`a(m) = floor(m/2)! * [x^m] A(x)`.
-/

namespace OMA.S_oeis_a194558

open PowerSeries

/-- The logarithm `Sum_{n≥1} G_n(x)^n / n`, computed coefficientwise. -/
noncomputable def logA (G : ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ n ∈ Finset.Icc 1 m, coeff m (G n ^ n) / n

/-- The g.f. `A(x) = exp(logA)`. -/
noncomputable def A (G : ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.subst (logA G) (PowerSeries.exp ℚ)

/-- A194558(m) = floor(m/2)! * [x^m] A(x). -/
noncomputable def a (G : ℕ → PowerSeries ℚ) (m : ℕ) : ℚ :=
  ((m / 2).factorial : ℚ) * coeff m (A G)

theorem main :
    ∀ G : ℕ → PowerSeries ℚ, (∀ n : ℕ, 1 ≤ n → G n = X + X * G n ^ n) →
      ∀ m : ℕ, ∃ z : ℤ, a G m = z := by
  sorry

end OMA.S_oeis_a194558
