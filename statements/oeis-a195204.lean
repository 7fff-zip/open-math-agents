import Mathlib

/-!
# A195204: Stieltjes continued fraction conjecture (Peter Bala)

Source: https://oeis.org/A195204
Credit: @max-otc

Claim: the ordinary generating function sum_{n>=0} P_n(x) z^n, with P_0 = 1 and
P_(n+1)(x) = x*(P_n(x) + P_n(x+1)), equals the Stieltjes continued fraction
1/(1 - a_1 z/(1 - a_2 z/(1 - a_3 z/ ...))) where a_(2k+1) = 2(x+k) (k >= 0) and a_(2k) = k (k >= 1).
Conventions: x is a rational number; the fraction is truncated at depth n+1 (the coefficient of z^n
only depends on the first n partial numerators), computed in PowerSeries over ℚ.
Not stated here: nothing; the triangle's coefficient form is encoded via the row polynomials.
-/

namespace OMA.S_oeis_a195204

/-- Row polynomials P_n evaluated at x, via P_(n+1)(x) = x*(P_n(x)+P_n(x+1)), P_0 = 1. -/
def P : ℕ → ℚ → ℚ
  | 0, _ => 1
  | n + 1, x => x * (P n x + P n (x + 1))

/-- Partial numerators: a_(2k+1) = 2(x+k), a_(2k) = k (index k starts at 1). -/
def a (x : ℚ) (k : ℕ) : ℚ :=
  if k % 2 = 1 then 2 * (x + ((k - 1) / 2 : ℕ)) else ((k / 2 : ℕ) : ℚ)

/-- Continued fraction truncated with m levels, starting at partial numerator index k. -/
noncomputable def cf (x : ℚ) : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | m + 1, k => (1 - PowerSeries.C (a x k) * PowerSeries.X * cf x m (k + 1))⁻¹

theorem main : ∀ (x : ℚ) (n : ℕ), PowerSeries.coeff n (cf x (n + 1) 1) = P n x := by
  sorry

end OMA.S_oeis_a195204
