import Mathlib

/-!
# OEIS A221671: maximum number of squares in a non-constant arithmetic progression of length n

Source: https://oeis.org/A221671
Credit: Sudharsan Rajendiran

A221671(n) (offset 1) is the maximum, over all arithmetic progressions `i, i+d, ..., i+(n-1)d` with
`d > 0`, of the number of squares among its terms. A193832 is the irregular triangle read by rows in
which row `m ≥ 1` lists `2m-1` copies of `2m-1` and `m` copies of `2m`. The entry notes that
`a(n) = A193832(n)` for `n < 53`, `n ≠ 5` (from the computations of González-Jiménez and Xarles), and
conjectures that `a(n) = A193832(n)` for all `n ≠ 5`. We state exactly this.

Conventions: progressions have integer terms (`i : ℤ`, `d : ℤ`, `d > 0`) and a square is an
integer `m^2` (`IsSquare` in `ℤ`); for rational progressions the count is the same after clearing
denominators by a square. The maximum is `sSup` of the attained counts (bounded by `n`).
A193832(n) is the `(n-1)`-th (0-indexed) entry of the concatenation of rows `1..n` (these rows
already have more than `n` entries).
-/

namespace OMA.S_oeis_a221671

/-- The number of squares among `i, i + d, ..., i + (n-1) d`. -/
noncomputable def numSq (n : ℕ) (i d : ℤ) : ℕ :=
  {t : ℕ | t < n ∧ IsSquare (i + (t : ℤ) * d)}.ncard

/-- A221671(n): the maximum number of squares in a non-constant AP of length `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ i d : ℤ, 0 < d ∧ c = numSq n i d}

/-- Row `m` of A193832: `2m-1` copies of `2m-1`, then `m` copies of `2m`. -/
def row (m : ℕ) : List ℕ := List.replicate (2 * m - 1) (2 * m - 1) ++ List.replicate m (2 * m)

/-- A193832(n) for `n ≥ 1`. -/
def A193832 (n : ℕ) : ℕ := ((List.range n).flatMap fun m => row (m + 1)).getD (n - 1) 0

/-- Conjecture: `A221671(n) = A193832(n)` for all `n ≥ 1`, `n ≠ 5`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 5 → a n = A193832 n := by
  sorry

end OMA.S_oeis_a221671
