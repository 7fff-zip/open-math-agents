import Mathlib

/-!
# A082130: Numbers k such that 2*k-1 and 2*k+1 are semiprimes.

Source: https://oeis.org/A082130
Credit: @sobrien032

Robert Israel's comment (August 13, 2018), in OEIS revision #22:
"Let p and q be distinct odd primes, and take a and b so that a*p - b*q = 1. Dickson's
conjecture implies there are infinitely many k such that 2*a+k*q and 2*b+k*p are prime,
in which case n = a*p + (k*q*p-1)/2 is in the sequence with 2*n-1 = (2*b+k*p)*q and
2*n+1 = (2*a+k*q)*p."

A semiprime is a product of two positive primes, with multiplicity, so prime squares
are included. A082130 lists the positive integers n for which 2*n-1 and 2*n+1 are both
semiprimes, in increasing order. The %O line is 1,1. The first index is 1 and the first
term greater than 1 is at position 1, with value 17. The claim concerns membership in
this sequence, so the definition uses its set of terms.

Dickson's conjecture is the general finite-family assertion for affine linear forms
with integer coefficients and positive slopes. Admissibility means that for each
positive prime there is an integer input at which the product of the forms is not
divisible by that prime. The conclusion gives infinitely many positive integer inputs
at which all values are positive primes.

The parameters p and q are distinct odd natural primes. Both a and b are integers
and every choice satisfying the displayed equation is covered. The parameter k in
the comment is an integer. With positive slopes the prime inputs are bounded below,
so their infinitude is equivalent to infinitude among positive k. Membership and the
two identities apply to every k giving the two positive primes. Division is in the
integers, and the numerator is even whenever those two values are prime, so the
quotient is exact. The entry has no other conjecture.
-/

namespace OMA.S_oeis_a082130

/-- The integer is equal to a positive natural prime. -/
def positivePrime (x : ℤ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ x = r

/-- A product of two positive primes, which may be equal. -/
def semiprime (x : ℤ) : Prop :=
  ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ x = (r : ℤ) * s

/-- The terms of A082130, whose increasing enumeration begins at index 1. -/
def terms : Set ℤ :=
  {n | 0 < n ∧ semiprime (2 * n - 1) ∧ semiprime (2 * n + 1)}

/-- Dickson's conjecture for every finite family of integer affine linear forms. -/
def dickson : Prop :=
  ∀ (m : ℕ) (slope shift : Fin m → ℤ),
    (∀ i, 0 < slope i) →
    (∀ r : ℕ, r.Prime → ∃ k : ℤ, ¬ (r : ℤ) ∣ ∏ i, (slope i * k + shift i)) →
    Set.Infinite {k : ℤ | 0 < k ∧ ∀ i, positivePrime (slope i * k + shift i)}

/-- Dickson's conjecture implies Israel's infinitude and semiprime construction. -/
theorem main :
    dickson →
    ∀ (p q : ℕ), p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
      ∀ (a b : ℤ), a * p - b * q = 1 →
        Set.Infinite {k : ℤ | positivePrime (2 * a + k * q) ∧
          positivePrime (2 * b + k * p)} ∧
        (∀ k : ℤ, positivePrime (2 * a + k * q) → positivePrime (2 * b + k * p) →
          let n := a * p + (k * q * p - 1) / 2
          n ∈ terms ∧ 2 * n - 1 = (2 * b + k * p) * q ∧
            2 * n + 1 = (2 * a + k * q) * p) := by
  sorry

end OMA.S_oeis_a082130
