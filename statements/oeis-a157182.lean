import Mathlib

/-!
# OEIS A157182: greedy square array with prime neighbor sums

Source: https://oeis.org/A157182
Credit: Sudharsan Rajendiran

A157182 is the square array, read by antidiagonals, filled the greedy way with positive integers,
each used at most once, such that horizontally and vertically adjacent entries add to a prime.
M. F. Hasler (Feb 2009) asks whether one can conjecture that this is a permutation of the positive
integers; we state that conjecture.

Conventions: cells are `(r, c) : ℕ × ℕ`; antidiagonal `s` is read as `(0, s), (1, s - 1), ..., (s, 0)`
(`nextPos`), so `pos n` is the cell of the `n`-th term (0-indexed; OEIS offset 1 means
`A157182(n + 1) = a n`). The neighbors of `(r, c)` that are filled before it are `(r - 1, c)` and
`(r, c - 1)`; the later neighbors impose their condition when they are filled. Each new entry is the
least positive integer not yet used whose sums with the already filled neighbors are prime
(matching the PARI program; the reading direction is irrelevant by the symmetry `r ↔ c`). In
`grid n` unfilled cells hold `0`.
-/

namespace OMA.S_oeis_a157182

/-- The next cell in the antidiagonal reading order. -/
def nextPos : ℕ × ℕ → ℕ × ℕ
  | (r, c) => if c = 0 then (0, r + 1) else (r + 1, c - 1)

/-- The cell of the `n`-th term (0-indexed). -/
def pos (n : ℕ) : ℕ × ℕ := nextPos^[n] (0, 0)

/-- `grid n`: the array after the first `n` cells have been filled greedily (unfilled cells are `0`). -/
noncomputable def grid : ℕ → ℕ × ℕ → ℕ
  | 0 => fun _ => 0
  | n + 1 =>
    Function.update (grid n) (pos n)
      (sInf {m : ℕ | 0 < m ∧ (∀ q, grid n q ≠ m) ∧
        (0 < (pos n).1 → ((grid n) ((pos n).1 - 1, (pos n).2) + m).Prime) ∧
        (0 < (pos n).2 → ((grid n) ((pos n).1, (pos n).2 - 1) + m).Prime)})

/-- `a n = A157182(n + 1)`: the `n`-th entry (0-indexed) of the array read by antidiagonals. -/
noncomputable def a (n : ℕ) : ℕ := grid (n + 1) (pos n)

theorem main : Function.Injective a ∧ Set.range a = {m : ℕ | 0 < m} := by
  sorry

end OMA.S_oeis_a157182
