import Mathlib

/-!
# A permutation sharing factors with (a+b)|a-b| (OEIS A353006)

Source: https://oeis.org/A353006
Credit: @jarrettbranch

A353006: *a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number that has not appeared
that shares a factor with (a(n-1) + a(n-2))*|a(n-1) - a(n-2)|.* It begins
`1, 2, 3, 5, 4, 6, 8, 7, 9, 10, …`. The comments: *The sequences is conjectured to be a
permutation of the positive integers.*

Conventions:
* "Shares a factor" means `gcd > 1`; `|x - y|` is `Nat.dist x y`.
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`, taken
  as `sInf` of the admissible numbers (so it is `0` if there were none, which `main` excludes).
  `x` is the last term and `y` the one before it.
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a353006

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else if l = [1] then 2 else
    sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m
      ((l.getLastD 0 + l.dropLast.getLastD 0) * Nat.dist (l.getLastD 0) (l.dropLast.getLastD 0))}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A353006: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a353006
