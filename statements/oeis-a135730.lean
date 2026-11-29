import Mathlib
/-
# A135730: the 3x-1 problem

Source: https://oeis.org/A135730

Iterating the map of A001281, namely `x -> 3x - 1` for odd `x` and
`x -> x / 2` for even `x`, every positive integer appears to end in one
of three cycles, whose smallest elements are `1`, `5` and `17`.  The
cycle with smallest element `1` is `(1, 2)`, the one with smallest
element `5` is `(5, 14, 7, 20, 10)`, and the third has smallest element
`17`.  This is the `3x - 1` analogue of the Collatz `3x + 1` problem.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that every positive integer reaches one of the three cycle
minima under iteration.  An independent implementation reproduced all
`10001` published step counts of the b-file exactly, and a scan of all
starting values up to `200000` found no orbit outside the three
cycles.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a135730

/-- The map `x -> 3x - 1` on odd numbers and `x -> x / 2` on even
numbers, as in A001281. -/
def threexMinusOne (x : ℕ) : ℕ := if x % 2 = 1 then 3 * x - 1 else x / 2

/-- Conjecture: every positive integer eventually reaches one of the
three known cycles of the `3x - 1` map, whose smallest elements are
`1`, `5` and `17`. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      threexMinusOne^[k] n = 1 ∨ threexMinusOne^[k] n = 5 ∨
        threexMinusOne^[k] n = 17 := by
  sorry

end OMA.S_oeis_a135730
