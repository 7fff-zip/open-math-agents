import Mathlib

/-!
# A140462: an empirical generating function for Turan's upper bound

Source: https://oeis.org/A140462 (Jonathan Vos Post; empirical g.f. by Colin Barker, May 04 2013)

A140462 is Turan's upper bound on the number of triangles of a two-dimensional simplicial
complex in which every minimal non-face has three vertices (Conjecture 1.2 of Frohmader).
The entry gives the bound explicitly (formula section):
a(n) = (5/2)*k^3 - (3/2)*k^2 if n = 3*k; (5/2)*k^3 + k^2 - (1/2)*k if n = 3*k+1;
(5/2)*k^3 + (7/2)*k^2 + k if n = 3*k+2, with offset 0.
The formula section also states the empirical g.f.
x^3*(x^3+2*x^2+x+1) / ((x-1)^4*(x^2+x+1)^2).

Formalization notes:
* `a n` is the explicit formula above, computed in ℚ, with k = n / 3 (floor division).
* The g.f. claim is stated by clearing the denominator, which has constant term 1 and is
  therefore invertible in ℚ⟦X⟧: the ordinary g.f. of `a` times
  (x-1)^4*(x^2+x+1)^2 equals x^3*(x^3+2*x^2+x+1).
-/

namespace OMA.S_oeis_a140462

/-- A140462(n), offset 0, by the explicit formula of the entry. -/
def a (n : ℕ) : ℚ :=
  if n % 3 = 0 then 5 / 2 * ((n / 3 : ℕ) : ℚ) ^ 3 - 3 / 2 * ((n / 3 : ℕ) : ℚ) ^ 2
  else if n % 3 = 1 then
    5 / 2 * ((n / 3 : ℕ) : ℚ) ^ 3 + ((n / 3 : ℕ) : ℚ) ^ 2 - 1 / 2 * ((n / 3 : ℕ) : ℚ)
  else 5 / 2 * ((n / 3 : ℕ) : ℚ) ^ 3 + 7 / 2 * ((n / 3 : ℕ) : ℚ) ^ 2 + ((n / 3 : ℕ) : ℚ)

/-- The empirical g.f.: Sum a(n) x^n = x^3*(x^3+2*x^2+x+1) / ((x-1)^4*(x^2+x+1)^2). -/
theorem main : PowerSeries.mk a *
    ((PowerSeries.X - 1) ^ 4 * (PowerSeries.X ^ 2 + PowerSeries.X + 1) ^ 2) =
    PowerSeries.X ^ 3 * (PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 2 + PowerSeries.X + 1) := by
  sorry

end OMA.S_oeis_a140462
