import Mathlib

/-!
# A144301: a(0) = a(1) = 1; thereafter a(n) = (2*n-3)*a(n-1) + a(n-2).

Source: https://oeis.org/A144301
Credit: @sobrien032

Definition (David Applegate and N. J. A. Sloane, 2008; offset 0):
`a 0 = a 1 = 1` and `a (n+2) = (2*n+1)*a (n+1) + a n` for all natural numbers `n`.
The first terms are 1, 1, 2, 7, 37, 266, 2431, 27007. The coefficient of `X^n`
in the ordinary generating function `gf` is `a n`, cast to the rationals.

Conjecture (Sergei N. Gladkovskii, November 19, 2013):
"G.f.: conjecture: 1 + x*(1-x)/(1-3*x+x^2)*Q(0), where Q(k) = 1 - 2*(k+1)*(2*k+1)*x^2/(2*(k+1)*(2*k+1)*x^2 - (1 - 3*x + x^2 - 4*x*k)*(1 - 7*x + x^2 - 4*x*k)/Q(k+1)); (continued fraction)."

The continued fraction is formal over the rationals. The tail indices start at zero,
and each tail has constant coefficient 1, as in the finite truncations with terminal
tail 1. Write `numerator k` for the common numerator and `diagonal k` for the
first quadratic factor. The second quadratic factor is `diagonal (k+1)`.
The recurrence first multiplies through by `Q(k+1)`, then clears its outer
denominator. The cleared denominator has constant coefficient -1, so the recurrence
is equivalent to the nested quotient. The outer generating-function denominator
`diagonal 0` has constant coefficient 1. The difference of two updates is
divisible by `X^2` times the difference of their input tails. The normalized
recursion therefore specifies the coefficientwise limit of the finite truncations.
This is the only formula explicitly identified as a conjecture in the OEIS entry.
-/

namespace OMA.S_oeis_a144301

/-- A144301 with its OEIS offset of zero. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => (2 * n + 1) * a (n + 1) + a n

/-- The ordinary generating function of A144301. -/
def gf : PowerSeries ℚ := PowerSeries.mk fun n => (a n : ℚ)

/-- The numerator of the tail update at level `k`. -/
noncomputable def numerator (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.C (2 * ((k : ℚ) + 1) * (2 * (k : ℚ) + 1)) * PowerSeries.X ^ 2

/-- The first quadratic factor of the tail update at level `k`. -/
noncomputable def diagonal (k : ℕ) : PowerSeries ℚ :=
  1 - 3 * PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.C (4 * (k : ℚ)) * PowerSeries.X

/-- Gladkovskii's ordinary generating function and its continued-fraction tails. -/
theorem main :
    ∃ Q : ℕ → PowerSeries ℚ,
      (∀ k, PowerSeries.constantCoeff (Q k) = 1) ∧
      (∀ k, (1 - Q k) * (numerator k * Q (k + 1) - diagonal k * diagonal (k + 1)) =
        numerator k * Q (k + 1)) ∧
      diagonal 0 * (gf - 1) = PowerSeries.X * (1 - PowerSeries.X) * Q 0 := by
  sorry

end OMA.S_oeis_a144301
