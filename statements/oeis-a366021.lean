import Mathlib

/-!
# A self-referential factor-sharing permutation (OEIS A366021)

Source: https://oeis.org/A366021
Credit: @jarrettbranch

A366021: *a(1) = 1; a(2) = 2; for n > 2, a(n) is the smallest positive number that has not yet
appeared that shares a factor with a(n-1) and, if a(n) < n, with a(n - a(n)).* It begins
`1, 2, 4, 6, 8, 10, 12, 9, 15, 3, …`. The comments: *The sequence is conjectured to be a
permutation of the positive integers.*

Conventions:
* "Shares a factor" means `gcd > 1`.
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`, taken
  as `sInf` of the admissible numbers (so it is `0` if there were none, which `main` excludes).
  With `n = l.length + 1` the index of the new term `m`, the term `a(n - m)` is the entry of `l`
  at position `n - m - 1` (0-based), i.e. `l.length - m`.
* `a k = next (pre k)` is the term `a(k+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a366021

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else if l = [1] then 2 else
    sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
      (m < l.length + 1 → 1 < Nat.gcd m (l.getD (l.length - m) 0))}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A366021: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a366021
