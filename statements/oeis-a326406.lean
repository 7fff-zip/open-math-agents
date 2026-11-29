import Mathlib

/-!
# OEIS A326406: Minesweeper sequence on the triangular maze

Source: https://oeis.org/A326406
Credit: Sudharsan Rajendiran

The positive integers are written on the grid `ℕ × ℕ` (row, column) starting with 1 in the top left
corner and continuing along the triangular maze of A056023 (boustrophedon antidiagonals): the `k`-th entry
(`k = 0, ..., d`) of the antidiagonal `d` holds `d(d+1)/2 + k + 1` and is at row `k`, column `d - k`
when `d` is odd, and at row `d - k`, column `k` when `d` is even. Then each prime is
replaced by `-1` and each nonprime by the number of primes in the (up to 8) adjacent grid cells
around it; `a(n)` is the number replacing `n` (offset 1).

The OEIS entry states two conjectures: `a(n) < 5` for all `n`, and the set of `n` with `a(n) = 4`
is unbounded. We state both, for `n ≥ 1`.

Conventions: the antidiagonal of `n ≥ 1` is the greatest `d` with `d(d+1)/2 < n`; adjacent cells
are those with row and column each differing by at most 1 (and not the cell itself); natural
subtraction in `r - 1`, `c - 1` exactly drops the cells outside the grid.
-/

namespace OMA.S_oeis_a326406

/-- The number written in the grid cell at row `r`, column `c`. -/
def val (r c : ℕ) : ℕ := (r + c) * (r + c + 1) / 2 + (if (r + c) % 2 = 1 then r else c) + 1

/-- The antidiagonal containing `n` (for `n ≥ 1`). -/
def diag (n : ℕ) : ℕ := Nat.findGreatest (fun d => d * (d + 1) / 2 < n) n

/-- The position `k` of `n` along its antidiagonal. -/
def pos (n : ℕ) : ℕ := n - 1 - diag n * (diag n + 1) / 2

/-- The row of the cell containing `n`. -/
def row (n : ℕ) : ℕ := if diag n % 2 = 1 then pos n else diag n - pos n

/-- The column of the cell containing `n`. -/
def col (n : ℕ) : ℕ := diag n - row n

/-- A326406(n): `-1` if `n` is prime, otherwise the number of primes in the cells adjacent to `n`. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1 else
    (((Finset.Icc (row n - 1) (row n + 1) ×ˢ Finset.Icc (col n - 1) (col n + 1)).filter
      (fun p => p ≠ (row n, col n) ∧ (val p.1 p.2).Prime)).card : ℤ)

theorem main : (∀ n : ℕ, 1 ≤ n → a n < 5) ∧ Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 4} := by
  sorry

end OMA.S_oeis_a326406
