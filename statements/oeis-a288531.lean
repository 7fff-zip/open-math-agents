import Mathlib

/-!
# OEIS A288531: greedy triangle built row by row from right to left

Source: https://oeis.org/A288531
Credit: Sudharsan Rajendiran

A288531 is the triangle `T(n,k)`, `1 <= k <= n`, read by rows in reverse order, in which each term
is the least positive integer such that no row, column, diagonal or antidiagonal contains a
repeated term; the `n`-th row is constructed from right to left, from column `n` down to column `1`.
The OEIS entry states Conjecture 3: every column is a permutation of the positive integers; and
Conjecture 4: every diagonal is a permutation of the right border, which gives the positive integers.
We state both as a conjunction, together with the (easy) fact that the right border is
`T(n,n) = n`, so that Conjecture 4 says every diagonal is a permutation of the positive integers.

Conventions: positions `(n, k)` are filled in the order `(1,1), (2,2), (2,1), (3,3), (3,2), (3,1), ...`;
`pos t` is the position of the `t`-th entry (from `0`), so `pos (n(n-1)/2 + (n-k)) = (n, k)`.
Positions `(n, k)` and `(n', k')` lie on a common row, column, diagonal or antidiagonal when
`n = n'`, `k = k'`, `n - k = n' - k'` or `n + k = n' + k'` respectively; this reproduces all 91
listed terms. Column `k` is `n ↦ T(n,k)` for `n >= k`, and diagonal `d` is `n ↦ T(n, n-d)` for
`n >= d + 1` (diagonal `0` is the right border).
-/

namespace OMA.S_oeis_a288531

/-- The position after `(n, k)`: move left in the row, or start the next row at its right end. -/
def nextPos (p : ℕ × ℕ) : ℕ × ℕ := if 1 < p.2 then (p.1, p.2 - 1) else (p.1 + 1, p.1 + 1)

/-- The position of the `t`-th entry (from `0`); `pos 0 = (1, 1)`. -/
def pos : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | t + 1 => nextPos (pos t)

/-- `(n, k)` and `(n', k')` share a row, column, diagonal or antidiagonal. -/
def onLine (p q : ℕ × ℕ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + q.2 = q.1 + p.2 ∨ p.1 + p.2 = q.1 + q.2

/-- The entry placed at position `p` after the entries `l` (as `(n, k, value)`): the least
positive integer not occurring on any line through `p`. -/
noncomputable def next (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ∀ e ∈ l, onLine (e.1, e.2.1) p → e.2.2 ≠ m}

/-- The first `t` entries, newest first, as `(n, k, value)`. -/
noncomputable def st : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | t + 1 => ((pos t).1, (pos t).2, next (st t) (pos t)) :: st t

/-- The value of the `t`-th entry (from `0`), at position `pos t`. -/
noncomputable def val (t : ℕ) : ℕ := next (st t) (pos t)

/-- `T(n, k)` for `1 <= k <= n`. -/
noncomputable def T (n k : ℕ) : ℕ := val (n * (n - 1) / 2 + (n - k))

theorem main :
    (∀ k : ℕ, 1 ≤ k → Set.BijOn (fun n => T n k) {n : ℕ | k ≤ n} {m : ℕ | 1 ≤ m}) ∧
    (∀ n : ℕ, 1 ≤ n → T n n = n) ∧
    (∀ d : ℕ, Set.BijOn (fun n => T n (n - d)) {n : ℕ | d + 1 ≤ n} {m : ℕ | 1 ≤ m}) := by
  sorry

end OMA.S_oeis_a288531
