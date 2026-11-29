import Mathlib

/-!
# OEIS A293456: G.f. A(x) satisfies A(9x - 8A(x)) = x - 49x^2

Source: https://oeis.org/A293456
Credit: Sudharsan Rajendiran

A293456(n) (offset 1) is the coefficient of `x^n` in the power series `A(x) = x + 7x^2 + ...`
satisfying `A(9x - 8A(x)) = x - 49x^2`. Vaclav Kotesovec conjectured (Oct 2017) that in
general, if `k > 0` and `A((k+2)x - (k+1)A(x)) = x - (kx)^2`, then
`a(n) ~ (-1)^n * c(k) * (k(k+1)/log(k+1))^n * n! / n^((k-1)/(k+1) + (k-2) log(k+1)/k)` for a constant
`c(k)`. This sequence is the case `k = 7`; we state that case: there is a real constant `c` with
`a(n) ~ (-1)^n * c * (56/log 8)^n * n! / n^(6/8 + 5 log(8)/7)`.

Formalization conventions: `A` is characterized as a power series over `ℚ` with zero constant
term, `[x^1] A = 1` (matching `a(1) = 1`), and `PowerSeries.subst (9X - 8A) A = X - 49X^2`
(composition of `A` after the inner series `9X - 8A`). These conditions determine `A`
uniquely: for `n ≥ 2` the coefficient of `x^n` in the composition is `-7a(n)` plus terms in
lower coefficients.
-/

namespace OMA.S_oeis_a293456

/-- `A` is the g.f. of A293456: `A(0) = 0`, `a(1) = 1` and `A(9x - 8A(x)) = x - 49x^2`. -/
def IsSol (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
    PowerSeries.subst (9 * PowerSeries.X - 8 * A) A = PowerSeries.X - 49 * PowerSeries.X ^ 2

theorem main :
    ∀ A : PowerSeries ℚ, IsSol A →
      ∃ c : ℝ,
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((PowerSeries.coeff n A : ℚ) : ℝ))
          (fun n : ℕ => (-1) ^ n * c * (56 / Real.log 8) ^ n * (n.factorial : ℝ) /
            (n : ℝ) ^ ((6 : ℝ) / 8 + 5 * Real.log 8 / 7)) := by
  sorry

end OMA.S_oeis_a293456
