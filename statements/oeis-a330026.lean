import Mathlib

/-!
# OEIS A330026

A330026: a(n) is the number of integers k > prime(n) such that all rows (after the initial
row) of the triangle of absolute differences of the (n+1)-tuple (prime(1), ..., prime(n), k)
all start with 1.

Source: https://oeis.org/A330026 (offset 1; data 1, 1, 2, 2, 5, 4, 5, 4, 5, 6, 10, ...)

Comment: Conjecture: Prime(n+1) is always between prime(n)+2 and prime(n)+2*a(n).

Formalization:
* `pr n` is the `n`-th prime with `pr 1 = 2` (Mathlib's `Nat.nth Nat.Prime` is 0-indexed).
* `diffRow l` is the row of absolute differences of consecutive entries of `l`, and `row l i`
  is the `i`-th row of the difference triangle of `l` (`row l 0 = l`).
* `Good n k` says that rows `1, ..., n` of the triangle of `(pr 1, ..., pr n, k)` (the rows
  after the initial one; the tuple has `n + 1` entries) all start with `1`.
* `a n` counts the integers `k > pr n` with `Good n k`.
* "Between" is read inclusively: `pr n + 2 ≤ pr (n + 1) ≤ pr n + 2 * a n`, for every `n ≥ 1`
  (the sequence's offset); the strict reading is stronger.
-/

namespace OMA.S_oeis_a330026

/-- The `n`-th prime, 1-indexed: `pr 1 = 2`. -/
noncomputable def pr (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Absolute differences of consecutive entries. -/
def diffRow (l : List ℤ) : List ℤ := List.zipWith (fun x y => |y - x|) l l.tail

/-- Row `i` of the triangle of absolute differences of `l`. -/
def row (l : List ℤ) : ℕ → List ℤ
  | 0 => l
  | i + 1 => diffRow (row l i)

/-- All rows after the initial one of the triangle of `(pr 1, ..., pr n, k)` start with `1`. -/
def Good (n k : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ n →
    (row ((List.range n).map (fun j => ((pr (j + 1) : ℕ) : ℤ)) ++ [(k : ℤ)]) i).head? = some 1

/-- A330026(n). -/
noncomputable def a (n : ℕ) : ℕ := Set.ncard {k : ℕ | pr n < k ∧ Good n k}

/-- The conjecture in A330026: prime(n+1) lies between prime(n)+2 and prime(n)+2*a(n). -/
theorem main : ∀ n : ℕ, 1 ≤ n → pr n + 2 ≤ pr (n + 1) ∧ pr (n + 1) ≤ pr n + 2 * a n := by
  sorry

end OMA.S_oeis_a330026
