import Mathlib

/-!
# OEIS A284189: square array of least unused integers coprime to their row, column and diagonals

Source: https://oeis.org/A284189
Credit: Sudharsan Rajendiran

A284189 is the square array `T(n,k)` (`n, k ≥ 1`) read by upward antidiagonals in which each term is
the least positive integer not yet appearing in the array that is coprime to all the terms in its
associated row, column, diagonal and antidiagonal. It begins with rows `1, 3, 4, 17, ...`;
`2, 7, 13, 15, ...`; `5, 11, 23, 14, ...`. The entry states two conjectures:
1. the array is a permutation of the natural numbers;
2. the prime factors of all the terms in each individual row, column and diagonal are permutations
   of the prime numbers (the main diagonal and the first row and column also contain `1`).
We state both as a conjunction. Conjecture 2 is stated as: for every row, every column and every
diagonal, each prime divides exactly one term of that line.

Conventions: positions `(n, k)` (row `n`, column `k`) are filled in reading order by upward
antidiagonals `(1,1); (2,1), (1,2); (3,1), (2,2), (1,3); ...`; `pos t` is the position of the
`t`-th entry (from `0`), and `a (t + 1) = val t` is the flattened sequence (offset 1; `a 0 = 0` is a
placeholder). Positions `(n, k)` and `(n', k')` are in the same row, column, diagonal or antidiagonal
when `n = n'`, `k = k'`, `n - k = n' - k'` or `n + k = n' + k'` respectively; this reproduces all 66
listed terms (checked numerically). Each new entry is the least positive integer not used before
and coprime to every earlier entry on one of its lines (a large prime always qualifies). `st t`
lists the first `t` entries, newest first, as `(n, k, value)`. Conjecture 1 is stated as
`Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}`. The diagonal through `(n₀, k₀)` is the set of positions
`(n, k)` with `n + k₀ = n₀ + k`.
-/

namespace OMA.S_oeis_a284189

/-- The position after `(n, k)` in reading order by upward antidiagonals. -/
def nextPos (p : ℕ × ℕ) : ℕ × ℕ := if 1 < p.1 then (p.1 - 1, p.2 + 1) else (p.2 + 1, 1)

/-- The position of the `t`-th entry (from `0`); `pos 0 = (1, 1)`. -/
def pos : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | t + 1 => nextPos (pos t)

/-- `(n, k)` and `(n', k')` share a row, column, diagonal or antidiagonal. -/
def onLine (p q : ℕ × ℕ) : Prop :=
  p.1 = q.1 ∨ p.2 = q.2 ∨ p.1 + q.2 = q.1 + p.2 ∨ p.1 + p.2 = q.1 + q.2

/-- The entry placed at position `p` after the entries `l` (as `(n, k, value)`). -/
noncomputable def next (l : List (ℕ × ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (∀ e ∈ l, e.2.2 ≠ m) ∧
    ∀ e ∈ l, onLine (e.1, e.2.1) p → Nat.Coprime m e.2.2}

/-- The first `t` entries, newest first, as `(n, k, value)`. -/
noncomputable def st : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => []
  | t + 1 => ((pos t).1, (pos t).2, next (st t) (pos t)) :: st t

/-- The value of the `t`-th entry (from `0`), at position `pos t`. -/
noncomputable def val (t : ℕ) : ℕ := next (st t) (pos t)

/-- A284189(n) for `n ≥ 1`: the flattened array. -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else val (n - 1)

/-- Conjectures 1 and 2 of the entry. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
    ∀ n₀ k₀ : ℕ, 1 ≤ n₀ → 1 ≤ k₀ → ∀ p : ℕ, p.Prime →
      (∃! t : ℕ, (pos t).1 = n₀ ∧ p ∣ val t) ∧
      (∃! t : ℕ, (pos t).2 = k₀ ∧ p ∣ val t) ∧
      (∃! t : ℕ, (pos t).1 + k₀ = n₀ + (pos t).2 ∧ p ∣ val t) := by
  sorry

end OMA.S_oeis_a284189
