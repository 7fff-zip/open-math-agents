import Mathlib

/-!
# OEIS A144014: e.g.f. satisfies A'(x) = 1 + x A(x)^4, A(0) = 1

Source: https://oeis.org/A144014
Credit: Sudharsan Rajendiran

A144014(n) is `n!` times the coefficient of `x^n` in the power series `A(x)` with `A(0) = 1` and
`A'(x) = 1 + x A(x)^4`. Vaclav Kotesovec (Feb 24 2014) gave
`a(n) ~ n^(n-1/6) * sqrt(2*Pi) / (3^(1/3) * GAMMA(1/3) * exp(n) * r^(n+2/3))`,
where `r = 0.52731343741213...`, noting that the multiplicative constant is conjectured (holds to 14
decimal places). We state this asymptotic equivalence, with `r` some real number in
`[0.52731343741213, 0.52731343741214)` (the entry gives `r` only numerically).

Conventions: `A` ranges over power series over `ℚ` with `A.coeff 0 = 1` and
`derivPS A = 1 + X * A ^ 4`, where `derivPS` is the formal derivative written coefficientwise; this
determines `A` uniquely (coefficient `n + 1` is fixed by the coefficients up to `n`).
Real powers are `Real.rpow`.
-/

namespace OMA.S_oeis_a144014

/-- Formal derivative: `(derivPS A).coeff m = (m + 1) * A.coeff (m + 1)`. -/
noncomputable def derivPS (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ((m + 1 : ℕ) : ℚ) * A.coeff (m + 1)

/-- The asymptotic main term with exponential constant `r`. -/
noncomputable def mainTerm (r : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((n : ℝ) - 1 / 6) * Real.sqrt (2 * Real.pi) /
    ((3 : ℝ) ^ ((1 : ℝ) / 3) * Real.Gamma (1 / 3) * Real.exp n * r ^ ((n : ℝ) + 2 / 3))

open PowerSeries in
theorem main :
    ∀ A : PowerSeries ℚ, A.coeff 0 = 1 → derivPS A = 1 + X * A ^ 4 →
      ∃ r : ℝ, 0.52731343741213 ≤ r ∧ r < 0.52731343741214 ∧
        Asymptotics.IsEquivalent Filter.atTop
          (fun n : ℕ => ((n.factorial : ℚ) * A.coeff n : ℝ)) (mainTerm r) := by
  sorry

end OMA.S_oeis_a144014
