import Mathlib

/-!
# A362406: the denominator identity for the inverse of X+sin(X)

Sources: https://oeis.org/A362406 and https://oeis.org/A306254.
Kaplan's construction: https://ozaner.github.io/dottie-number/#kaplans-series.
Formalization: 7fff-zip with Codex (gpt-6-astra).

A362406 is the reduced denominator of [X^(2n+1)] F, where F is the
formal compositional inverse of X+sin(X). Its conjecture is
A362406(n) = 2*A306254(n)/4^(n+1), for every n>=0.

The second sequence consists of the denominators of the rational factors
in Kaplan's Taylor series for the Dottie number. To express those factors
without analytic choices, center f(x)=x-cos(x) at pi/2:
f(pi/2+t)=pi/2+t+sin(t), so its centered inverse is pi/2+F(t).
Kaplan evaluates that Taylor series at t=-pi/2, giving pi/2+F(-pi/2).
Thus its rational factor of pi^(2n+1) is exactly kaplanCoefficient below.
The extra 1/2 occurs only for n=0; together with F's linear term it gives
r_0=1/4. For n>0 the factors have the negative sign in the source examples
and Mathematica construction. Signs do not change reduced denominators.

Both sequences are defined using Mathlib's rational reduced denominator
and actual sine and series reversion. Neither definition assumes the
denominator conjecture or any parity property of the coefficients.
This is a statement about the rational Taylor factors; it does not ask
for or assume an analytic convergence theorem for the Dottie series.
-/

open scoped PowerSeries
open PowerSeries
noncomputable section
namespace OMA.S_oeis_a362406

def inverseSeries : PowerSeries ℚ := (X+sin ℚ).substInvOfIsUnit (by
  have h : coeff 1 (X+sin ℚ : PowerSeries ℚ)=2 := by
    norm_num [PowerSeries.sin]
  rw [h]
  exact isUnit_iff_ne_zero.mpr (by norm_num))

def inverseCoefficient (n : ℕ) : ℚ := coeff (2*n+1) inverseSeries

def kaplanCoefficient (n : ℕ) : ℚ :=
  (if n=0 then 1/2 else 0)+coeff (2*n+1) (rescale (-1/2:ℚ) inverseSeries)

theorem main : ∀ n : ℕ,
    (inverseCoefficient n).den=2*(kaplanCoefficient n).den/4^(n+1) := by
  sorry

end OMA.S_oeis_a362406
