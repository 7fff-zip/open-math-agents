import Mathlib

/-!
# OEIS A351509: limit of (P(n) - 1)/(2x)^n for an iterated inverse square root

Source: https://oeis.org/A351509
Credit: Sudharsan Rajendiran

A351509 (offset 0) has g.f. `A(x) = lim_{n -> oo} (P(n) - 1)/(2x)^n`, where `P(1,x) = 1/sqrt(1 - 4x)`
and `P(n+1,x) = 1/sqrt(1 - 4x + 4x/P(n,x))` for `n >= 1` (terms 1, 1, 4, 13, 48, 162, 600, ...).
Vaclav Kotesovec conjectured (Mar 05 2022) that `a(n) ~ 4^n/n`. We state this conjecture.

Conventions: `P(n,x)` are formal power series over `ℚ`; `1/sqrt(F)` for `F` with constant term `1`
is characterized as the unique series `Q` with constant coefficient `1` and `Q^2 * F = 1`, and
`4x/P(n,x)` is `4 X * (P n)⁻¹` (the field inverse of power series, valid since the constant term is
`1`). The limit is coefficientwise: for `n >= 1` the coefficient of `x^m` in `(P(n) - 1)/(2x)^n` is
`coeff (m + n) (P n) / 2^n`, and `a m` is its limit as `n -> oo` (in `ℝ`). We state: for every family
`P` satisfying the defining recursion and every `a` that is this coefficientwise limit,
`a m ~ 4^m / m`.
-/

namespace OMA.S_oeis_a351509

open PowerSeries

/-- `P` is the family `P(1,x) = 1/sqrt(1-4x)`, `P(n+1,x) = 1/sqrt(1 - 4x + 4x/P(n,x))` (`n >= 1`). -/
def IsP (P : ℕ → PowerSeries ℚ) : Prop :=
  (coeff 0 (P 1) = 1 ∧ P 1 ^ 2 * (1 - 4 * X) = 1) ∧
    ∀ n : ℕ, 1 ≤ n →
      coeff 0 (P (n + 1)) = 1 ∧ P (n + 1) ^ 2 * (1 - 4 * X + 4 * X * (P n)⁻¹) = 1

/-- `a` is the coefficientwise limit of `(P(n) - 1)/(2x)^n`. -/
def IsLimitSeq (P : ℕ → PowerSeries ℚ) (a : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, Filter.Tendsto (fun n : ℕ => ((coeff (m + n) (P n) / 2 ^ n : ℚ) : ℝ))
    Filter.atTop (nhds (a m))

theorem main :
    ∀ (P : ℕ → PowerSeries ℚ) (a : ℕ → ℝ), IsP P → IsLimitSeq P a →
      Asymptotics.IsEquivalent Filter.atTop a (fun m : ℕ => (4 : ℝ) ^ m / m) := by
  sorry

end OMA.S_oeis_a351509
