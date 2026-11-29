import Mathlib

/-!
# A permutation sharing a factor with n + a(n) (OEIS A357595)

Source: https://oeis.org/A357595
Credit: @jarrettbranch

A357595: *Lexicographically earliest infinite sequence of distinct positive integers such that
a(n+1) is the least k != j, for which gcd(k, j) > 1; j = n + a(n).* It begins
`1, 4, 2, 10, 6, 22, 7, 8, 12, 3, …`. The comments: *Conjectured to be a permutation of the
positive integers.*

Conventions:
* The sequence is built greedily: after the terms `a(1), …, a(n)` (the list `l`, of length `n`),
  `a(n+1)` is the least unused `k ≠ j` with `gcd(k, j) > 1`, where `j = n + a(n)`. (This
  reproduces the data; a suitable `k` always exists, e.g. a large multiple of `j`.)
* `pre n` is the list of the first `n` terms and `a n = next (pre n)` is the term `a(n+1)`
  (indices shifted to start at `0`); `next` uses `sInf`, so it would be `0` if no `k` existed.
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a357595

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else
    sInf {k | 0 < k ∧ k ∉ l ∧ k ≠ l.length + l.getLastD 0 ∧
      1 < Nat.gcd k (l.length + l.getLastD 0)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A357595: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a357595
