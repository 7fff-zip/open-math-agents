import Mathlib

/-!
# OEIS A326409: Minesweeper sequence along the Hilbert curve

Source: https://oeis.org/A326409
Credit: Sudharsan Rajendiran

Place the positive integers on the grid of cells `(x, y)` (row `x`, column `y`, 0-indexed, 1 in the
top left corner) along the Hilbert curve of A163361 / A163363 (here starting downwards: 1, 2 below
it, 3 to the right of 2, 4 above 3). Each prime is replaced by `-1` and each nonprime by the number
of primes in the (up to 8) adjacent grid cells around it; A326409(n) is the value replacing `n`
(offset 1). Witold Tatkiewicz conjectured (Oct 2019) that the set of `n` with `a(n) = 4` is
unbounded; we state this as `Set.Infinite`.

Conventions: `hIdx k x y` is the 0-based position of the cell `(x, y)` along the Hilbert curve of
the `2^k × 2^k` block (the standard recursive xy-to-d algorithm). For even `k` these curves extend
each other, giving the infinite curve; `hval x y` uses the even level `2 (x + y + 1)`, which
contains the cell. The cell holding `n` has coordinates below `4 n`, so `a n` sums the mine count
over the unique such cell.
-/

namespace OMA.S_oeis_a326409

/-- The 0-based index of the cell `(x, y)` along the Hilbert curve filling the
`2^k × 2^k` block with corner cell `(0, 0)`, starting along the row coordinate `x`. -/
def hIdx : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, x, y =>
    let s := 2 ^ k
    let rx := x / s
    let ry := y / s
    let q := if rx = 0 then (if ry = 0 then 0 else 1) else (if ry = 0 then 3 else 2)
    if ry = 0 then
      (if rx = 0 then s * s * q + hIdx k (y % s) (x % s)
        else s * s * q + hIdx k (s - 1 - y % s) (s - 1 - x % s))
    else s * s * q + hIdx k (x % s) (y % s)

/-- The positive integer placed on the cell `(x, y)` along the infinite Hilbert curve. -/
def hval (x y : ℕ) : ℕ := hIdx (2 * (x + y + 1)) x y + 1

/-- The number of primes in the grid cells adjacent (including diagonally) to the cell `(x, y)`. -/
def mines (x y : ℕ) : ℕ :=
  ((Finset.Icc (x - 1) (x + 1) ×ˢ Finset.Icc (y - 1) (y + 1)).filter
    (fun c => c ≠ (x, y) ∧ (hval c.1 c.2).Prime)).card

/-- A326409(n): `-1` if `n` is prime, otherwise the number of primes adjacent to the cell holding `n`. -/
def a (n : ℕ) : ℤ :=
  if n.Prime then -1 else
    ∑ c ∈ (Finset.range (4 * n) ×ˢ Finset.range (4 * n)).filter (fun c => hval c.1 c.2 = n),
      (mines c.1 c.2 : ℤ)

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = 4} := by
  sorry

end OMA.S_oeis_a326409
