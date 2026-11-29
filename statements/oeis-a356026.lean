import Mathlib

/-!
# The left-first variant of Kimberling's expulsion array (OEIS A356026)

Source: https://oeis.org/A356026
Credit: @jarrettbranch

Kimberling's expulsion array (A035486) starts with the row `1, 2, 3, …`; row `n` has its diagonal
term in position `n`, and the next row lists the terms right and left of the diagonal term
alternately, nearest first: first right, first left, second right, second left, …, and then the
remaining terms on the right. Its diagonal is `a = A007063`. Starting each row on the left instead
gives the array whose diagonal is `b = A356026`. The comments list: *Conjectures involving
a = A007063 and b = A356026: (1) Every positive integer is eventually expelled in a and in b.
(2) a(n) < b(n) for infinitely many n. (3) a(n) > b(n) for infinitely many n. (4) a(n) = b(n) for
infinitely many n.*

Conventions:
* Rows and positions are indexed from `0`: `row s 0 i = i + 1`, the diagonal term of row `n` is
  `row s n n`, and `s = true` means "start on the left". With `L_j = row s n (n-1-j)` and
  `R_j = row s n (n+1+j)`, row `n+1` is `L_0, R_0, L_1, R_1, …, L_{n-1}, R_{n-1}, R_n, R_{n+1}, …`
  when `s = true`, and `R_0, L_0, …` when `s = false`. This reproduces both sequences.
* `a n = row false n n` and `b n = row true n n` are the terms `a(n+1)`, `b(n+1)`.
* "Every positive integer is eventually expelled" means it occurs as a diagonal term.
* `main` states the four conjectures, as a conjunction.
-/

namespace OMA.S_oeis_a356026

/-- The expulsion array; `s = true` starts each new row on the left. -/
def row (s : Bool) : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | n + 1, i =>
    if i < 2 * n then
      (if (i % 2 = 0 ↔ s = true) then row s n (n - 1 - i / 2) else row s n (n + 1 + i / 2))
    else row s n (i + 1)

/-- The diagonal of Kimberling's expulsion array, A007063. -/
def a (n : ℕ) : ℕ := row false n n

/-- The diagonal of the left-first variant, A356026. -/
def b (n : ℕ) : ℕ := row true n n

/-- The four conjectures of A356026. -/
theorem main : (∀ m, 0 < m → (∃ n, a n = m) ∧ ∃ n, b n = m) ∧
    {n | a n < b n}.Infinite ∧ {n | b n < a n}.Infinite ∧ {n | a n = b n}.Infinite := by
  sorry

end OMA.S_oeis_a356026
