import Mathlib

/-!
# OEIS A056636: conjecturally largest even integer that is a sum of two primes in at most n ways

Source: https://oeis.org/A056636
Credit: Sudharsan Rajendiran

A056636(n) (offset 0) is the conjecturally largest even integer which is the sum of two primes in
at most n ways. The listed values a(0), ..., a(45) are conjectural (a(0) = 2 encodes the Goldbach
conjecture that every even number ≥ 4 is a sum of two primes). We state that all listed values are
correct: for each listed index i, the value v = a(i) is even, is a sum of two primes in at most i
ways, and every even m > v is a sum of two primes in more than i ways.

Conventions: the number of ways r(m) counts unordered pairs, i.e. primes p ≤ m/2 with m - p prime;
`terms.getD i 0` is a(i).
-/

namespace OMA.S_oeis_a056636

/-- The number of ways to write m = p + q with primes p ≤ q. -/
def r (m : ℕ) : ℕ :=
  ((Finset.Icc 1 (m / 2)).filter fun p => p.Prime ∧ (m - p).Prime).card

/-- The listed terms a(0), ..., a(45) of A056636. -/
def terms : List ℕ :=
  [2, 12, 68, 128, 152, 188, 332, 398, 398, 488, 632, 692, 692, 992, 992, 992, 1112, 1112,
    1412, 1412, 1448, 1718, 1718, 1718, 1718, 2048, 2252, 2252, 2672, 2672, 2672, 2936, 2936,
    2936, 2978, 3092, 3092, 3218, 3272, 3296, 3632, 3632, 3754, 4022, 4058, 4412]

theorem main :
    ∀ i : ℕ, i < terms.length →
      Even (terms.getD i 0) ∧ r (terms.getD i 0) ≤ i ∧
        ∀ m : ℕ, Even m → terms.getD i 0 < m → i < r m := by
  sorry

end OMA.S_oeis_a056636
