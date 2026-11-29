import Mathlib

/-!
# OEIS A108630

A108630: Expansion of g.f.: (1+x-sqrt(1-2*x-7*x^2-8*x^3-4*x^4))/(2*(1+x+x^2)).

Source: https://oeis.org/A108630 (offset 1; data 1, 1, 2, 6, 17, 54, 178, 606, 2116, ...)

Conjecture (R. J. Mathar, Sep 27 2014): D-finite with recurrence
(n-1)*a(n) = (n-4)*a(n-1) +8*(n-4)*a(n-2) +(17*n-77)*a(n-3) +(19*n-100)*a(n-4)
  +12*(n-6)*a(n-5) +4*(n-7)*a(n-6).

Formalization: a(n) is the coefficient of x^n of the generating function in the NAME, over Q.
The square root is the power series with constant term 1, i.e. the binomial series
(1 + X)^(1/2) composed with R - 1, where R = 1 - 2x - 7x^2 - 8x^3 - 4x^4. The constant
coefficient of the series is 0 and the coefficient of x^1 is 1 = a(1), matching the offset 1.
The recurrence is stated for every n >= 7, the range in which a(n-6) lies within the offset.
-/

namespace OMA.S_oeis_a108630
open PowerSeries
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - 7 * X ^ 2 - 8 * X ^ 3 - 4 * X ^ 4
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)
noncomputable def a (n : ℕ) : ℚ :=
  coeff n ((1 + X - S) * (2 * (1 + X + X ^ 2) : PowerSeries ℚ)⁻¹)
theorem main : ∀ n : ℕ, 7 ≤ n →
    ((n : ℚ) - 1) * a n = ((n : ℚ) - 4) * a (n - 1) + 8 * ((n : ℚ) - 4) * a (n - 2)
      + (17 * (n : ℚ) - 77) * a (n - 3) + (19 * (n : ℚ) - 100) * a (n - 4)
      + 12 * ((n : ℚ) - 6) * a (n - 5) + 4 * ((n : ℚ) - 7) * a (n - 6) := by
  sorry
end OMA.S_oeis_a108630
