import Mathlib

/-!
# A195205: continued fraction conjecture for the row polynomials

Source: https://oeis.org/A195205

Credit: @max-otc

Claim: with P_0 = 1 and P_(n+1)(x) = x*(P_n(x) + 2*P_n(x+1)), the o.g.f. sum_{n>=0} P_n(x) z^n equals the
Stieltjes-type continued fraction 1/(1 - 3xz/(1 - 2z/(1 - 3(x+1)z/(1 - 4z/(1 - 3(x+2)z/(1 - 6z/(1 - ...))))))).
Convention: the partial numerators are c_(2j) = 3(x+j) and c_(2j+1) = 2(j+1) (read from the displayed pattern 3x, 2, 3(x+1), 4, 3(x+2), 6, 3(x+3), 8).
The identity is formalized as: for every n, the z^n coefficient of the depth-N truncation equals P_n for all large N.
-/

namespace OMA.S_oeis_a195205

open Polynomial

/-- Row polynomials via P_(n+1)(x) = x*(P_n(x) + 2*P_n(x+1)), P_0 = 1. -/
noncomputable def P : ℕ → Polynomial ℤ
  | 0 => 1
  | n + 1 => X * (P n + 2 * (P n).comp (X + 1))

/-- Partial numerators (coefficients of z) of the continued fraction. -/
noncomputable def c (m : ℕ) : Polynomial ℤ :=
  if m % 2 = 0 then 3 * (X + Polynomial.C ((m / 2 : ℕ) : ℤ)) else Polynomial.C ((m + 1 : ℕ) : ℤ)

/-- Truncation of the continued fraction starting at index m with N levels. -/
noncomputable def cf : ℕ → ℕ → PowerSeries (Polynomial ℤ)
  | 0, _ => 1
  | N + 1, m => PowerSeries.invOfUnit (1 - (c m • PowerSeries.X) * cf N (m + 1)) 1

theorem main : ∀ n : ℕ, ∃ N0 : ℕ, ∀ N ≥ N0, PowerSeries.coeff n (cf N 0) = P n := by
  sorry

end OMA.S_oeis_a195205
