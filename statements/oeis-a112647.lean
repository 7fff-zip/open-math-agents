import Mathlib

/-!
# A112647: smallest x with abs(sigma(x+1) - sigma(x)) = n, or 0 if no solution exists

Source: https://oeis.org/A112647

Name (from the entry): a(n)=x is the smallest solution to abs(sigma(x+1)-sigma(x))=n, or 0 if
no solution exists.

Conjecture (unsigned comment in the entry, so by its author Labos Elemer, Sep 28 2005):
The known values plus conjectured zero values are: 14, 2, 1, 3, 6, 9, 5, 7, 62, 0, 13, 25, 22,
16, 12, 32, 11, 0, 104, 18, 837, 17, 19, 63, 46, 0, 28, 0, 116, 24, 58, 31, 2222, 0, 39, 242, 23,
0, 147, 0, 30, 675, 29, 35, 52, 0, 777, 0, 40, 0, 435, 0, 42, 36, 41, 0, 91, 0, 67, 0, 65, 99, 0,
195, 110, 80, 53, 48, 124, 0, 243, 0, 70, 97.

(The entry adds: The zero values are based on a search up to 10000000.)

Formalization notes.
* sigma is the sum of divisors, `σ 1` (ArithmeticFunction.sigma 1), A000203.
* x ranges over the positive integers, as sigma is a function on positive integers. (Mathlib
  has σ 1 0 = 0; allowing x = 0 would give abs(σ 1 1 - σ 1 0) = 1 and so a(1) = 0, whereas the
  entry has a(1) = 2.)
* The difference is taken in ℤ and its absolute value is a natural number (Int.natAbs).
* a(n) is the infimum of the set of solutions; sInf of the empty set of naturals is 0, which is
  the entry's convention 0 if no solution exists.
* Offset 0: the list above is a(0), a(1), ..., a(73) (74 values; the data section starts
  14, 2, 1, 3, 6, 9, 5, 7, 62 = a(0..8)). The conjecture is stated exactly as the list identity
  (List.range 74).map a = [the 74 values], i.e. both the listed known values and the listed
  zero values (at n = 9, 17, 25, 27, 33, 37, 39, 45, 47, 49, 51, 55, 57, 59, 62, 69, 71).
-/

namespace OMA.S_oeis_a112647

open scoped ArithmeticFunction.sigma

/-- a(n): the smallest positive x with abs(σ 1 (x + 1) - σ 1 x) = n, or 0 if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ Int.natAbs ((σ 1 (x + 1) : ℤ) - (σ 1 x : ℤ)) = n}

/-- The conjectured values a(0), ..., a(73). -/
theorem main : (List.range 74).map a =
    [14, 2, 1, 3, 6, 9, 5, 7, 62, 0, 13, 25, 22, 16, 12, 32, 11, 0, 104, 18, 837, 17, 19, 63,
     46, 0, 28, 0, 116, 24, 58, 31, 2222, 0, 39, 242, 23, 0, 147, 0, 30, 675, 29, 35, 52, 0,
     777, 0, 40, 0, 435, 0, 42, 36, 41, 0, 91, 0, 67, 0, 65, 99, 0, 195, 110, 80, 53, 48, 124,
     0, 243, 0, 70, 97] := by
  sorry

end OMA.S_oeis_a112647
