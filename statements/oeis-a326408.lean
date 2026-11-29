import Mathlib

/-!
# OEIS A326408: Minesweeper sequence along a square maze

Source: https://oeis.org/A326408
Credit: Sudharsan Rajendiran

Place the positive integers on the grid of cells `(x, y)` (row `x ≥ 1`, column `y ≥ 1`, starting
with 1 in the top left corner) along the square maze of A081344. Each prime is replaced by `-1`
and each nonprime by the number of primes in the (up to 8) adjacent grid cells around it; A326408(n)
is the value replacing `n` (offset 1). Witold Tatkiewicz conjectured (Oct 2019) that the set of `n`
with `a(n) = 4` is unbounded; we state this as `Set.Infinite`.

Conventions: `sq x y` is the square-array numbering of A060734 (`y^2 - x + 1` if `x < y`, else
`(x - 1)^2 + y`), and the maze `maze x y` uses `sq x y` when `y < x` with `x` even or `x < y` with
`y` even, and `sq y x` otherwise (this is the Mathematica program of the entry). `maze` is a
bijection from the cells onto the positive integers, and the cell holding `n` has coordinates at
most `n`, so `a n` sums the mine count over the unique cell holding `n`.
-/

namespace OMA.S_oeis_a326408

/-- The square-array numbering of A060734 of the cell in row `x` and column `y` (1-indexed). -/
def sq (x y : ℕ) : ℕ := if x < y then y ^ 2 - x + 1 else (x - 1) ^ 2 + y

/-- The square-maze numbering of A081344 of the cell in row `x` and column `y` (1-indexed). -/
def maze (x y : ℕ) : ℕ :=
  if (y < x ∧ Even x) ∨ (x < y ∧ Even y) then sq x y else sq y x

/-- The number of primes in the grid cells adjacent (including diagonally) to the cell `(x, y)`. -/
def mines (x y : ℕ) : ℕ :=
  ((Finset.Icc (x - 1) (x + 1) ×ˢ Finset.Icc (y - 1) (y + 1)).filter
    (fun c => c ≠ (x, y) ∧ 1 ≤ c.1 ∧ 1 ≤ c.2 ∧ (maze c.1 c.2).Prime)).card

/-- A326408(n): `-1` if `n` is prime, otherwise the number of primes adjacent to the cell holding `n`. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1 else
    ∑ c ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun c => maze c.1 c.2 = n),
      (mines c.1 c.2 : ℤ)

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 4} := by
  sorry

end OMA.S_oeis_a326408
