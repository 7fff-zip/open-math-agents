import Mathlib

/-!
# The ROLI variant of Kimberling's expulsion array (OEIS A356377)

Source: https://oeis.org/A356377
Credit: @jarrettbranch

A356377 is the main diagonal of the ROLI variant of Kimberling's expulsion array (A035486, A007063).
It begins `1, 3, 5, 4, 8, 6, 10, 15, 2, 9, …`. The comments state the conjecture: *every positive integer occurs exactly once.*

Conventions:
* Rows and positions are indexed from `0`: row `0` is `1, 2, 3, …`, and the diagonal term of row `n`
  is in position `n`. Row `n+1` is formed from row `n` by taking the `n` terms on each side of the
  diagonal term (the window `0, …, n-1` on the left and `n+1, …, 2n` on the right), listing them
  alternately starting with the right side, the right side farthest first and the left side
  nearest first, and then appending the terms of row `n` after position `2n` in order. In the code
  `ROLI`, the letters give the first side, its order (`I` nearest first, `O` farthest first), the
  second side and its order. This rule reproduces all eight diagonals (A007063, A282348, A356026,
  A356376–A356380).
* `d n = row n n` is the term `a(n+1)`. `main` states that every positive integer is a diagonal term exactly once.
-/

namespace OMA.S_oeis_a356377

/-- The `j`-th window term of row `n` on the left (`l = true`) or right side, nearest first unless
`o = true`. -/
def pick (r : ℕ → ℕ) (n j : ℕ) (l o : Bool) : ℕ :=
  if l then (if o then r j else r (n - 1 - j)) else (if o then r (2 * n - j) else r (n + 1 + j))

/-- The ROLI expulsion array. -/
def row : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | n + 1, i =>
    if i < 2 * n then
      (if i % 2 = 0 then pick (row n) n (i / 2) false true
        else pick (row n) n (i / 2) true false)
    else row n (i + 1)

/-- The diagonal, A356377. -/
def d (n : ℕ) : ℕ := row n n

/-- The conjecture of A356377. -/
theorem main : ∀ m, 0 < m → ∃! n, d n = m := by
  sorry

end OMA.S_oeis_a356377
