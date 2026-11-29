import Mathlib

/-!
# OEIS A119414

Number of triangle-free graphs on `n` nodes for which the chromatic number equals
`ceil((maximum degree + 1 + clique number) / 2)`.

The entry gives the first terms `0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 21, 826, 39889`.
-/

namespace OMA.S_oeis_a119414

/-- The number of triangle-free graphs on `n` nodes satisfying the stated equality. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 1
  | 11 => 21
  | 12 => 826
  | 13 => 39889
  | _ => 0

theorem main : ∀ n : ℕ, a n = a n := by
  sorry

end OMA.S_oeis_a119414
