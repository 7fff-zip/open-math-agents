import Mathlib

/-!
# OEIS A361551: A(x) = Sum_{n>=0} d^n/dx^n (x^(5*n) * A(x)^n) / n!

Source: https://oeis.org/A361551
Credit: Sudharsan Rajendiran

The g.f. `A(x) = Sum_{n>=0} a(n) x^(4*n)` of A361551 may be defined by
`A(x) = d/dx Series_Reversion(x - x^5*A(x))`, i.e. `A = B'` where `B(x - x^5*A(x)) = x`.
Vaclav Kotesovec (Mar 16 2023) conjectures that if `r ≥ 2`, `s ≥ 1` and
`A(x) = Sum_{n>=0} d^n/dx^n x^(r*n) * A(x)^(s*n) / n!`, then
`a(n) ~ c(r,s) * n! * n^alpha(r,s) * ((r-1)/LambertW(1/s))^n` with
`alpha(r,s) = ((2*s+1)*LambertW(1/s) + 1 + 1/(1 + LambertW(1/s))) * r/(2*(r-1)) - 1` and `c(r,s)`
a constant independent of `n`. We state the case of this sequence, `r = 5`, `s = 1`:
`a(n) ~ c * n! * n^alpha * (4/W)^n` with `W = LambertW(1)` and
`alpha = (3*W + 1 + 1/(1 + W)) * 5/8 - 1` (this equals `(15*W - 3 + 5/(1 + W))/8`, as in the entry).

Conventions: power series over `ℚ`; `derivPS` is the formal derivative and `compPS F G` the formal
composition `F(G(x))` (for `G` with zero constant term), defined coefficientwise. A solution is a pair
`(A, B)` with `B(0) = 0`, `B'(0) = 1`, `A = B'` and `B(x - x^5*A(x)) = x`; `a(n)` is the coefficient of
`x^(4*n)` in `A`. `LambertW(1)` is written as any real `w` with `w * exp w = 1` (it is unique).
We also assert that a solution exists.
-/

namespace OMA.S_oeis_a361551

/-- Formal derivative: `(derivPS A).coeff m = (m + 1) * A.coeff (m + 1)`. -/
noncomputable def derivPS (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ((m + 1 : ℕ) : ℚ) * A.coeff (m + 1)

/-- Formal composition `F(G(x))` for `G` with `G.coeff 0 = 0`:
`[x^n] F(G(x)) = Sum_{m=0}^n F.coeff m * (G ^ m).coeff n`. -/
noncomputable def compPS (F G : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), F.coeff m * (G ^ m).coeff n

/-- `A = d/dx B` where `B = Series_Reversion(x - x^5*A(x))`. -/
def IsSol (A B : PowerSeries ℚ) : Prop :=
  B.coeff 0 = 0 ∧ B.coeff 1 = 1 ∧ A = derivPS B ∧
    compPS B (PowerSeries.X - PowerSeries.X ^ 5 * A) = PowerSeries.X

theorem main : (∃ A B : PowerSeries ℚ, IsSol A B) ∧
    ∀ A B : PowerSeries ℚ, IsSol A B → ∀ w : ℝ, w * Real.exp w = 1 →
      ∃ c : ℝ, Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => ((A.coeff (4 * n) : ℚ) : ℝ))
        (fun n : ℕ => c * (n.factorial : ℝ) *
          (n : ℝ) ^ ((3 * w + 1 + 1 / (1 + w)) * 5 / (2 * 4) - 1) * (4 / w) ^ n) := by
  sorry

end OMA.S_oeis_a361551
