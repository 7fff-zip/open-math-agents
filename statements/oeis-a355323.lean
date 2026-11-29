import Mathlib

/-!
# Common diagonal terms of two expulsion arrays (OEIS A355323)

Source: https://oeis.org/A355323
Credit: @jarrettbranch

A355323 lists the `k` with `A007063(k) = A356026(k)`, where A007063 is the diagonal of Kimberling's
expulsion array and A356026 the diagonal of its left-first variant. Its known terms are
`1, 2, 3, 371, 5131, 9250, 26664`, and the comments: *It is conjectured that this is an infinite
sequence.*

Conventions:
* Rows and positions are indexed from `0`: `row s 0 i = i + 1`, the diagonal term of row `n` is
  `row s n n`, and `s = true` means "start on the left". With `L_j = row s n (n-1-j)` and
  `R_j = row s n (n+1+j)` (nearest first), row `n+1` is
  `L_0, R_0, L_1, R_1, …, L_{n-1}, R_{n-1}, R_n, R_{n+1}, …` when `s = true`, and `R_0, L_0, …`
  when `s = false` (Kimberling's original array A035486). This reproduces both diagonals.
* `a n = row false n n = A007063(n+1)` and `b n = row true n n = A356026(n+1)`.
-/

namespace OMA.S_oeis_a355323

/-- The expulsion array; `s = true` starts each new row on the left. -/
def row (s : Bool) : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | n + 1, i =>
    if i < 2 * n then
      (if (i % 2 = 0 ↔ s = true) then row s n (n - 1 - i / 2) else row s n (n + 1 + i / 2))
    else row s n (i + 1)

/-- A355323 is infinite. -/
theorem main : {n : ℕ | row false n n = row true n n}.Infinite := by
  sorry

end OMA.S_oeis_a355323
