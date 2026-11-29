import Mathlib

/-!
# A coprime sequence with distinct differences (OEIS A354688)

Source: https://oeis.org/A354688
Credit: @jarrettbranch

A354688: *a(1) = 1; for n > 1, a(n) is the smallest positive number that has not yet appeared that
is coprime to a(n-1) and the difference |a(n) - a(n-1)| is distinct from all previous
differences.* It begins `1, 2, 5, 3, 7, 12, 19, 4, 13, 21, …`. The comments: *The sequence is
conjectured to be a permutation of the positive integers.*

Conventions:
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`, taken
  as `sInf` of the admissible numbers (so it is `0` if there were none, which `main` excludes).
  The previous differences of `l` are `|l[i+1] - l[i]|`, computed with `Nat.dist`.
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a354688

/-- The differences between consecutive entries of `l`. -/
def diffs (l : List ℕ) : List ℕ := List.zipWith Nat.dist l.tail l

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.getLastD 0) ∧
      Nat.dist m (l.getLastD 0) ∉ diffs l}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A354688: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a354688
