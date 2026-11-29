import Mathlib

/-!
# A296362: Number of monohedral disk tilings of type C^t_{5,n}.

Source: https://oeis.org/A296362

Conjecture (from the formula section of the entry, Colin Barker, Jan 09 2018):
G.f.: 2*x*(1 + 763*x + 905*x^2 + 1871*x^3 + 2142*x^4 + 2318*x^5 + 2333*x^6 + 1022*x^7
+ 602*x^8 - 348*x^9 - 1422*x^10 - 1599*x^11 - 2949*x^12 - 3041*x^13 - 2413*x^14 - 2329*x^15
- 316*x^16 - 538*x^17 + 175*x^18 + 703*x^19 + 562*x^20 + 1446*x^21 + 852*x^22 + 147*x^23
+ 48*x^24 - 646*x^25 - 6*x^26 + 224*x^27 + 16*x^28 + 184*x^29 - 310*x^30 + 107*x^31)
/ ((1 - x)^9*(1 + x)^2*(1 + x^2)*(1 + x + x^2)^3*(1 + x^3 + x^6)*(1 + x + x^2 + x^3 + x^4
+ x^5 + x^6)) (conjectured).

Formalization notes.
* The sequence is named in the OEIS by a geometric description (monohedral disk tilings of
  type C^t_{5,n}, from the paper of Haddley and Worsley). It is taken here through the formula
  of the entry (Andrew Howroyd, Jan 09 2018): a(n) = 2*Sum_{i=0..10} A241926(i, n*(10-i)) for
  n > 1, together with a(1) = 2 from the data of the entry (offset 1).
* A241926(n, k), the number of necklaces with n black and k white beads, is computed by its
  formula (Sum_{d | gcd(n,k)} phi(d)*binomial((n+k)/d, n/d))/(n+k), as in the PARI program of
  A296362 (which also evaluates it at n = 0 and at k = 0). This is the function `U`; the
  division is carried out in the rationals (it is exact), and the divisions (n+k)/d, n/d are
  exact natural-number divisions since d divides gcd(n,k). With this formula the sequence
  reproduces all 1000 terms of the b-file of the entry (2, 1532, 6402, 19884, ...).
* With offset 1 the g.f. is Sum_{n>=1} a(n)*x^n = x * Sum_{n>=0} a(n+1)*x^n, a power series
  over the rationals; the quotient is a product with the inverse of the denominator (whose
  constant coefficient is 1).
-/

namespace OMA.S_oeis_a296362

open PowerSeries

/-- A241926(n, k) = (Sum_{d | gcd(n,k)} phi(d)*binomial((n+k)/d, n/d))/(n+k). -/
noncomputable def U (n k : ℕ) : ℚ :=
  (∑ d ∈ (Nat.gcd n k).divisors, ((Nat.totient d : ℚ) * ((n + k) / d).choose (n / d))) / (n + k)

/-- a(1) = 2 and a(n) = 2*Sum_{i=0..10} A241926(i, n*(10-i)) for n > 1. -/
noncomputable def a (n : ℕ) : ℚ :=
  if n = 1 then 2 else 2 * ∑ i ∈ Finset.range 11, U i (n * (10 - i))

theorem main :
    X * PowerSeries.mk (fun n => a (n + 1)) =
      2 * X * (1 + 763 * X + 905 * X ^ 2 + 1871 * X ^ 3 + 2142 * X ^ 4 + 2318 * X ^ 5
        + 2333 * X ^ 6 + 1022 * X ^ 7 + 602 * X ^ 8 - 348 * X ^ 9 - 1422 * X ^ 10
        - 1599 * X ^ 11 - 2949 * X ^ 12 - 3041 * X ^ 13 - 2413 * X ^ 14 - 2329 * X ^ 15
        - 316 * X ^ 16 - 538 * X ^ 17 + 175 * X ^ 18 + 703 * X ^ 19 + 562 * X ^ 20
        + 1446 * X ^ 21 + 852 * X ^ 22 + 147 * X ^ 23 + 48 * X ^ 24 - 646 * X ^ 25
        - 6 * X ^ 26 + 224 * X ^ 27 + 16 * X ^ 28 + 184 * X ^ 29 - 310 * X ^ 30
        + 107 * X ^ 31) *
      ((1 - X) ^ 9 * (1 + X) ^ 2 * (1 + X ^ 2) * (1 + X + X ^ 2) ^ 3 * (1 + X ^ 3 + X ^ 6) *
        (1 + X + X ^ 2 + X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6))⁻¹ := by
  sorry

end OMA.S_oeis_a296362
