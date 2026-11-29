import Mathlib

/-!
# OEIS A326405: Minesweeper sequence on the antidiagonal grid

Source: https://oeis.org/A326405
Credit: Sudharsan Rajendiran

The positive integers are written on the grid `ℕ × ℕ` (row, column) starting with 1 in the top left
corner and continuing along ascending antidiagonals: the `k`-th entry (`k = 0, ..., d`) of the
antidiagonal `d` is at row `k`, column `d - k`, and holds `d(d+1)/2 + k + 1`. Then each prime is
replaced by `-1` and each nonprime by the number of primes in the (up to 8) adjacent grid cells
around it; `a(n)` is the number replacing `n` (offset 1).

The OEIS entry states two conjectures: `a(n) < 5` for all `n`, and the set of `n` with `a(n) = 4`
is unbounded. We state both, for `n ≥ 1`.

Conventions: the antidiagonal of `n ≥ 1` is the greatest `d` with `d(d+1)/2 < n`; adjacent cells
are those with row and column each differing by at most 1 (and not the cell itself); natural
subtraction in `r - 1`, `c - 1` exactly drops the cells outside the grid.
-/

namespace OMA.S_oeis_a326405

/-- The number written in the grid cell at row `r`, column `c`. -/
def val (r c : ℕ) : ℕ := (r + c) * (r + c + 1) / 2 + r + 1

/-- The antidiagonal containing `n` (for `n ≥ 1`). -/
def diag (n : ℕ) : ℕ := Nat.findGreatest (fun d => d * (d + 1) / 2 < n) n

/-- The row of the cell containing `n`. -/
def row (n : ℕ) : ℕ := n - 1 - diag n * (diag n + 1) / 2

/-- The column of the cell containing `n`. -/
def col (n : ℕ) : ℕ := diag n - row n

/-- A326405(n): `-1` if `n` is prime, otherwise the number of primes in the cells adjacent to `n`. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1 else
    (((Finset.Icc (row n - 1) (row n + 1) ×ˢ Finset.Icc (col n - 1) (col n + 1)).filter
      (fun p => p ≠ (row n, col n) ∧ (val p.1 p.2).Prime)).card : ℤ)

theorem main : (∀ n : ℕ, 1 ≤ n → a n < 5) ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 4} := by
  sorry

end OMA.S_oeis_a326405
