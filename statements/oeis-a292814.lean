import Mathlib

/-!
# OEIS A292814: G.f. A(x) satisfies A(6x - 5A(x)) = x - 16x^2

Source: https://oeis.org/A292814
Credit: Sudharsan Rajendiran

A292814(n) (offset 1) is the coefficient of `x^n` in the power series `A(x) = x + 4x^2 + ...`
satisfying `A(6x - 5A(x)) = x - 16x^2`. Vaclav Kotesovec conjectured (Oct 2017) that in
general, if `k > 0` and `A((k+2)x - (k+1)A(x)) = x - (kx)^2`, then
`a(n) ~ (-1)^n * c(k) * (k(k+1)/log(k+1))^n * n! / n^((k-1)/(k+1) + (k-2) log(k+1)/k)` for a constant
`c(k)`. This sequence is the case `k = 4`; we state that case: there is a real constant `c` with
`a(n) ~ (-1)^n * c * (20/log 5)^n * n! / n^(3/5 + 2 log(5)/4)`.

Formalization conventions: `A` is characterized as a power series over `ℚ` with zero constant
term, `[x^1] A = 1` (matching `a(1) = 1`), and `PowerSeries.subst (6X - 5A) A = X - 16X^2`
(composition of `A` after the inner series `6X - 5A`). These conditions determine `A`
uniquely: for `n ≥ 2` the coefficient of `x^n` in the composition is `-4a(n)` plus terms in
lower coefficients.
-/

namespace OMA.S_oeis_a292814

/-- `A` is the g.f. of A292814: `A(0) = 0`, `a(1) = 1` and `A(6x - 5A(x)) = x - 16x^2`. -/
def IsSol (A : PowerSeries ℚ) : Prop :=
  PowerSeries.constantCoeff A = 0 ∧ PowerSeries.coeff 1 A = 1 ∧
    PowerSeries.subst (6 * PowerSeries.X - 5 * A) A = PowerSeries.X - 16 * PowerSeries.X ^ 2

theorem main :
    ∀ A : PowerSeries ℚ, IsSol A →
      ∃ c : ℝ,
        Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((PowerSeries.coeff n A : ℚ) : ℝ))
          (fun n : ℕ => (-1) ^ n * c * (20 / Real.log 5) ^ n * (n.factorial : ℝ) /
            (n : ℝ) ^ ((3 : ℝ) / 5 + 2 * Real.log 5 / 4)) := by
  sorry

end OMA.S_oeis_a292814
