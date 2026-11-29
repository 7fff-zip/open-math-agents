import Mathlib

/-!
# A364119: a(n) = 7*A364115(n) - 17*A364115(n-1).

Source: https://oeis.org/A364119
Credit: @trnorga

A364115 (offset 0) is defined in the entry by the Maple program

  A364115 := n -> coeff(series(1/(1-x)*LegendreP(n, (1+x)/(1-x))^4, x, 21), x, n),

that is, A364115(n) = [x^n] (1-x)^(-1) * P_n((1+x)/(1-x))^4, where P_n is the Legendre
polynomial; A364119 is a(n) = 7*A364115(n) - 17*A364115(n-1) for n >= 1 (offset 1).

The coefficient is computed as follows. P_n(t) = sum_j C(n,j) * C(n+j,j) * ((t-1)/2)^j, and
for t = (1+x)/(1-x) we have (t-1)/2 = x/(1-x); also [x^r] (1-x)^(-(s+1)) = C(r+s, s). Hence,
with only quadruples i + j + k + l <= n contributing,

  A364115(n) = sum over i, j, k, l <= n of
                 C(n,i)C(n+i,i) * C(n,j)C(n+j,j) * C(n,k)C(n+k,k) * C(n,l)C(n+l,l) * C(n,i+j+k+l),

which is the finite sum defining A364115 below. Controls (computed out of band): the values at
n = 0..15 are 1, 9, 289, 14409, 908001, 65898009, 5246665201, 445752724041, 39731504675041,
3674479246416009, 349918540195094289, 34125049533650776281, 3394306634561379583281,
343284252364774351717641, 35215197976859176290014289, 3657148830889736882170190409,
matching the b-file of A364115, and a(1..6) = 46, 1870, 95950, 6111054, 445850046, 35606390254,
matching the b-file of A364119.

Conjecture of the entry (labelled 1 there; note a(1) = 46):

  the supercongruences a(p) == a(1) (mod p^5) hold for all primes p >= 7
  (checked in the entry up to p = 101).

Only this one claim is stated. Remarks of the same entry, not stated here: for r >= 2,
a(p^r) == a(p^(r-1)) (mod p^(3r+3)) for all primes p >= 7; and the rational sequence
b(n) = A364115(n)^63 / A364115(n-1)^17 is conjectured to satisfy both supercongruences.
-/

namespace OMA.S_oeis_a364119

/-- A364115(n) = [x^n] (1-x)^(-1) * P_n((1+x)/(1-x))^4, in the binomial form derived above. -/
def A364115 (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      (n.choose i : ℤ) * ((n + i).choose i : ℤ) * (n.choose j : ℤ) * ((n + j).choose j : ℤ) *
        (n.choose k : ℤ) * ((n + k).choose k : ℤ) * (n.choose l : ℤ) * ((n + l).choose l : ℤ) *
          (n.choose (i + j + k + l) : ℤ)

/-- A364119: a(n) = 7*A364115(n) - 17*A364115(n-1), for n >= 1 (the OEIS offset). -/
def a (n : ℕ) : ℤ := 7 * A364115 n - 17 * A364115 (n - 1)

/-- Conjecture of A364119: a(p) is congruent to a(1) modulo p^5 for every prime p >= 7. -/
theorem main : ∀ p : ℕ, p.Prime → 7 ≤ p → a p ≡ a 1 [ZMOD (p : ℤ) ^ 5] := by
  sorry

end OMA.S_oeis_a364119
