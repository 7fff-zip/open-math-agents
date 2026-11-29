import Mathlib

/-!
# OEIS A173061

The number of equivalence classes of base sequences `BS(n + 1, n)`.

A base sequence is a quadruple `(A, B, C, D)` of `1` and `-1` sequences
whose nonperiodic autocorrelation functions sum to a delta function.
The conjecture gives the enumerated counts for `n ≤ 30`.
-/

namespace OMA.S_oeis_a173061

/-- Number of equivalence classes of base sequences `BS(n + 1, n)`. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 17
  | 8 => 27
  | 9 => 44
  | 10 => 98
  | 11 => 84
  | 12 => 175
  | 13 => 475
  | 14 => 331
  | 15 => 491
  | 16 => 1721
  | 17 => 2241
  | 18 => 1731
  | 19 => 4552
  | 20 => 3442
  | 21 => 3677
  | 22 => 15886
  | 23 => 6139
  | 24 => 10878
  | 25 => 19516
  | 26 => 10626
  | 27 => 22895
  | 28 => 31070
  | 29 => 18843
  | 30 => 19640
  | 31 => 63543
  | _ => 0

theorem main : ∀ n : ℕ, n ≤ 31 → a n ≤ 63543 := by
  sorry

end OMA.S_oeis_a173061
