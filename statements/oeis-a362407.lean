import Mathlib

/-!
# A362407: the numerator identity for the inverse of X+sin(X)

Sources: https://oeis.org/A362407 and https://oeis.org/A302977.
Kaplan's construction: https://ozaner.github.io/dottie-number/#kaplans-series.
Formalization: 7fff-zip with Codex (gpt-6-astra).

A362407 is the reduced numerator of [X^(2n+1)] F, where F is the formal
compositional inverse of X+sin(X). Its conjecture, for every n>=0, is
A362407(n)=abs(A302977(n)).

The second sequence consists of the numerators of the rational factors
in Kaplan's Taylor series for the Dottie number. Centering f(x)=x-cos(x)
at pi/2 gives f(pi/2+t)=pi/2+t+sin(t), with centered inverse pi/2+F(t).
Kaplan evaluates that Taylor series at t=-pi/2, giving pi/2+F(-pi/2).
Its rational factor of pi^(2n+1) is kaplanCoefficient below. The extra
1/2 occurs only at n=0, yielding r_0=1/4. For n>0 these factors have the
negative sign in the source examples and Mathematica construction.

Use Mathlib's actual sine, series reversion, and signed reduced numerator.
The absolute value is applied only to the Kaplan numerator, as in the
source; positivity of the inverse coefficients is part of the proof.
No arithmetic or positivity assumption is included in these definitions.
This concerns rational Taylor factors, not analytic convergence.
-/

open scoped PowerSeries
open PowerSeries
noncomputable section
namespace OMA.S_oeis_a362407

def inverseSeries : PowerSeries ℚ := (X+sin ℚ).substInvOfIsUnit (by
  have h : coeff 1 (X+sin ℚ : PowerSeries ℚ)=2 := by
    norm_num [PowerSeries.sin]
  rw [h]
  exact isUnit_iff_ne_zero.mpr (by norm_num))

def inverseCoefficient (n : ℕ) : ℚ := coeff (2*n+1) inverseSeries

def kaplanCoefficient (n : ℕ) : ℚ :=
  (if n=0 then 1/2 else 0)+coeff (2*n+1) (rescale (-1/2:ℚ) inverseSeries)

theorem main : ∀ n : ℕ,
    (inverseCoefficient n).num=|(kaplanCoefficient n).num| := by
  sorry

end OMA.S_oeis_a362407
