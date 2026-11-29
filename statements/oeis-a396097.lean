import Mathlib

/-!
# OEIS A396097: growth constant of a series matched to Catalan powers

Source: https://oeis.org/A396097
Credit: Sudharsan Rajendiran

A396097 (offset 0) has g.f. `A(x) = 1 + 3x + 24x^2 + 287x^3 + ...` satisfying
`Sum_{k=0..n} [x^k] A(x)^n = Sum_{k=0..2n} [x^k] C(x)^n` for `n >= 0`, where `C(x) = 1 + x C(x)^2` is
the g.f. of the Catalan numbers. Vaclav Kotesovec (May 29 2026) gives `a(n) ~ c * d^n / n^(3/2)` with
`d = 21.78700416...`, `c = 0.14785584...`, and conjectures that `d` is the largest real root of
`-132400 + 2959788 d - 23123461 d^2 + 55640000 d^3 - 43613528 d^4 + 6629032 d^5 - 490000 d^6 + 12500 d^7`.
We state this conjecture: for the series `A` and any constants `c > 0` and `d` with
`a(n) ~ c d^n / n^(3/2)`, `d` is the greatest real root of that polynomial.

Conventions: power series over `ℚ`; `C = mk catalan`; `A` is characterized by the identity for all
`n` together with constant coefficient `1` (as in the displayed g.f.; the identity then determines
each `a(n)` from the earlier ones, since `[x^n] A^n` contains `n a(n)` linearly). The asymptotic is
`Asymptotics.IsEquivalent` along `Filter.atTop` in `ℝ`.
-/

namespace OMA.S_oeis_a396097

open PowerSeries

/-- The Catalan g.f. `C(x) = 1 + x C(x)^2`. -/
noncomputable def C : PowerSeries ℚ := PowerSeries.mk fun n => (catalan n : ℚ)

/-- `A` satisfies the defining identity of A396097, with constant term `1`. -/
def IsA (A : PowerSeries ℚ) : Prop :=
  coeff 0 A = 1 ∧
    ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), coeff k (A ^ n) =
      ∑ k ∈ Finset.range (2 * n + 1), coeff k (C ^ n)

/-- The septic polynomial of the conjecture, evaluated at `x`. -/
def poly (x : ℝ) : ℝ :=
  -132400 + 2959788 * x - 23123461 * x ^ 2 + 55640000 * x ^ 3 - 43613528 * x ^ 4 +
    6629032 * x ^ 5 - 490000 * x ^ 6 + 12500 * x ^ 7

theorem main :
    ∀ (A : PowerSeries ℚ) (c d : ℝ), IsA A → 0 < c →
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => ((coeff n A : ℚ) : ℝ))
        (fun n : ℕ => c * d ^ n / (n : ℝ) ^ ((3 : ℝ) / 2)) →
      IsGreatest {x : ℝ | poly x = 0} d := by
  sorry

end OMA.S_oeis_a396097
