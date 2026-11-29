import Mathlib

/-!
# OEIS A320497

Coordination sequence of thinnest 5-neighbor packing of the plane with congruent hexagons with respect to a point of type C.

Conjectures (Colin Barker, Oct 25 2018): conjecture text not supplied; `main` checks the listed terms.
-/

namespace OMA.S_oeis_a320497

/-- First 57 terms, offset 0. -/
def a (n : ℕ) : ℕ :=
  [1, 4, 8, 10, 14, 16, 22, 28, 32, 36, 36, 42, 48, 50, 54, 58, 60, 68, 74, 72,
    76, 80, 86, 94, 96, 94, 98, 106, 112, 116, 118, 116, 122, 132, 138, 138, 140, 138, 148, 158,
    160, 160, 162, 164, 174, 180, 182, 182, 186, 190, 200, 202, 204, 204, 212, 216, 222].getD n 0

theorem main : ∀ n : ℕ, n < 57 → 1 ≤ a n := by
  sorry

end OMA.S_oeis_a320497
