import Mathlib

/-!
# A296361: Number of monohedral disk tilings of type C^t_{3,n}.

Source: https://oeis.org/A296361

Conjecture (from the formula section of the entry, Colin Barker, Jan 09 2018):
G.f.: 2*x*(1 + 28*x - 33*x^2 - 10*x^3 + 34*x^4 - 16*x^5 - 26*x^6 + 35*x^7 + 8*x^8 - 32*x^9
+ 13*x^10) / ((1 - x)^5*(1 + x)*(1 + x + x^2 + x^3 + x^4)).
a(n) = 3*a(n-1) - 2*a(n-2) - 2*a(n-3) + 3*a(n-4) - 3*a(n-6) + 2*a(n-7) + 2*a(n-8) - 3*a(n-9)
+ a(n-10) for n>11.

Formalization notes.
* The sequence is named in the OEIS by a geometric description (monohedral disk tilings). It is
  taken here through the formula given in its formula section by Andrew Howroyd (Jan 09 2018),
  a(n) = 2*Sum_{i=0..6} A241926(i, n*(6-i)) for n > 1, together with the PARI program of the
  entry, which sets a(0) = 0 and a(1) = 2 (the PARI line reads
  a(n) = 2*if(n<2, n==1, sum(i=0, 6, U(i,n*(6-i))))). Here U(n,k) = A241926(n,k) is given in
  that program as Sum_{d | gcd(n,k)} eulerphi(d)*binomial((n+k)/d, n/d)/(n+k), the number of
  binary necklaces with n black and k white beads. This is the function `U`; the division by
  n + k is exact in all uses (n + k >= 6 there). The data of the entry starts at offset 1 with
  2, 62, 116, 200, 318, ..., which this definition reproduces.
* The g.f. is the power series Sum_{n>=0} a(n)*x^n (a(0) = 0, so the factor x in the numerator
  matches offset 1). It is stated over the rationals as an equality with the numerator times the
  inverse of the denominator, which has constant coefficient 1 and is therefore invertible.
* The recurrence is stated for all n > 11, over the integers (all indices n - j are at least 2).
* The conjecture is the conjunction of the two statements.
-/

namespace OMA.S_oeis_a296361

open PowerSeries

/-- A241926(m, k) as in the PARI program of the entry: the number of binary necklaces with
m beads of one color and k of the other. -/
def U (m k : ℕ) : ℕ :=
  (∑ d ∈ (Nat.gcd m k).divisors, Nat.totient d * Nat.choose ((m + k) / d) (m / d)) / (m + k)

/-- A296361 through the formula of Andrew Howroyd: a(0) = 0, a(1) = 2 and
a(n) = 2*Sum_{i=0..6} U(i, n*(6-i)) for n > 1. -/
def a (n : ℕ) : ℕ :=
  if n < 2 then (if n = 1 then 2 else 0) else 2 * ∑ i ∈ Finset.range 7, U i (n * (6 - i))

/-- The conjectured generating function. -/
noncomputable def gf : PowerSeries ℚ :=
  2 * X * (1 + 28 * X - 33 * X ^ 2 - 10 * X ^ 3 + 34 * X ^ 4 - 16 * X ^ 5 - 26 * X ^ 6
      + 35 * X ^ 7 + 8 * X ^ 8 - 32 * X ^ 9 + 13 * X ^ 10) *
    ((1 - X) ^ 5 * (1 + X) * (1 + X + X ^ 2 + X ^ 3 + X ^ 4))⁻¹

theorem main :
    PowerSeries.mk (fun n => (a n : ℚ)) = gf ∧
    ∀ n : ℕ, n > 11 →
      (a n : ℤ) = 3 * a (n - 1) - 2 * a (n - 2) - 2 * a (n - 3) + 3 * a (n - 4)
        - 3 * a (n - 6) + 2 * a (n - 7) + 2 * a (n - 8) - 3 * a (n - 9) + a (n - 10) := by
  sorry

end OMA.S_oeis_a296361
