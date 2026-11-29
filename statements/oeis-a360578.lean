import Mathlib

/-!
# OEIS A360578: A(x) = Series_Reversion( x - x*A'(x)*A(x) )

Source: https://oeis.org/A360578
Credit: Sudharsan Rajendiran

The g.f. `A(x) = Sum_{n>=1} a(n) x^n` of A360578 satisfies `A(x - x*A'(x)*A(x)) = x`
(with `A(0) = 0`, `A'(0) = 1`). Vaclav Kotesovec (Feb 22 2023) gives
`a(n) ~ c * n! * n^alfa / LambertW(1)^n` with numerically determined `alfa = 1.5447806483693...`
and `c = 0.02888888614196...`, and conjectures `alfa = 2*(2*LambertW(1) - 1 + 1/(1 + LambertW(1)))`.
We state: for the solution `A`, there is a real constant `c` with
`a(n) ~ c * n! * n^alfa / W^n` where `alfa` is this closed form.

Conventions: power series over `ℚ`; `derivPS` is the formal derivative and `compPS F G` the formal
composition `F(G(x))` (for `G` with zero constant term), defined coefficientwise. `LambertW(1)` is the
omega constant, written as any real `w` with `w * exp w = 1` (it is unique). Asymptotic equivalence
is `Asymptotics.IsEquivalent Filter.atTop`. We also assert that a solution `A` exists.
-/

namespace OMA.S_oeis_a360578

/-- Formal derivative: `(derivPS A).coeff m = (m + 1) * A.coeff (m + 1)`. -/
noncomputable def derivPS (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ((m + 1 : ℕ) : ℚ) * A.coeff (m + 1)

/-- Formal composition `F(G(x))` for `G` with `G.coeff 0 = 0`:
`[x^n] F(G(x)) = Sum_{m=0}^n F.coeff m * (G ^ m).coeff n`. -/
noncomputable def compPS (F G : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1), F.coeff m * (G ^ m).coeff n

/-- The defining equation: `A(0) = 0`, `A'(0) = 1` and `A(x - x*A'(x)*A(x)) = x`. -/
def IsSol (A : PowerSeries ℚ) : Prop :=
  A.coeff 0 = 0 ∧ A.coeff 1 = 1 ∧
    compPS A (PowerSeries.X - PowerSeries.X * derivPS A * A) = PowerSeries.X

theorem main : (∃ A : PowerSeries ℚ, IsSol A) ∧
    ∀ A : PowerSeries ℚ, IsSol A → ∀ w : ℝ, w * Real.exp w = 1 →
      ∃ c : ℝ, Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => ((A.coeff n : ℚ) : ℝ))
        (fun n : ℕ => c * (n.factorial : ℝ) *
          (n : ℝ) ^ (2 * (2 * w - 1 + 1 / (1 + w))) / w ^ n) := by
  sorry

end OMA.S_oeis_a360578
