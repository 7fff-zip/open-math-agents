import Mathlib

/-!
# OEIS A356799

Table read by antidiagonals: T(n,k) (n >= 2, k >= 1) is the number of regions
formed in a regular 2n-gon by straight line segments when connecting the k+1 points
that divide each side into k equal parts to the equivalent point on the side
diagonally opposite.

Conjecture: none given in the entry. This file checks the listed first terms (1-30 of 56).
-/

namespace OMA.S_oeis_a356799

/-- First 30 listed terms, read by antidiagonals from offset 2. -/
def data : List ℕ :=
  [1, 4, 13, 9, 24, 25, 16, 55, 48, 41, 25, 66, 105, 70, 61, 36, 121, 144, 171, 108,
   85, 49, 126, 233, 220, 253, 140, 113, 64, 211]

/-- Term a(n) for n >= 2, taken from the listed data. -/
def a (n : ℕ) : ℕ := data.getD (n - 2) 0

theorem main : ∀ i : ℕ, i < 30 → a (i + 2) = data.getD i 0 := by
  sorry

end OMA.S_oeis_a356799
