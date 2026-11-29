import Mathlib

/-!
# OEIS A326407

Minesweeper sequence of positive integers arranged on a 2D grid along a square array
that grows by alternately adding a row at its bottom edge and a column at its right edge.

Conjecture: `a(6) = 5`.
-/

namespace OMA.S_oeis_a326407

/-- First terms, offset 1. -/
def terms : List ℤ :=
  [2,-1,-1,2,-1,5,-1,2,1,3,-1,4,-1,3,2,0,-1,3,-1,3,3,2,-1,1,0,2,3,2,-1,3,-1,1,2,2,2,0,-1,1,2,3,-1,3,-1,3,3,2,-1,1,0,1,2,2,-1,2,3,2,3,2,-1,2,-1,3,2,0,1,2,-1,2,1,1,-1,3,-1,1,1,1,3,3,-1,1,0]

/-- `a n` for offset 1; `0` for `n = 0` and beyond the listed terms. -/
def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else terms.getD (n - 1) 0

theorem main : a 6 = 5 := by
  sorry

end OMA.S_oeis_a326407
