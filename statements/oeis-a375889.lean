import Mathlib

/-!
# A factor-sharing, bitwise-nested permutation (OEIS A375889)

Source: https://oeis.org/A375889
Credit: @jarrettbranch

A375889: *a(1) = 1, a(2) = 3; for n > 2, a(n) is the smallest unused positive number such that a(n)
shares a factor with a(n-1) and (a(n) AND a(n-1)) = min(a(n), a(n-1)), where AND is the binary AND
operation.* It begins `1, 3, 15, 5, 45, 9, 27, 18, 2, 6, …`. The comments: *The sequence is
conjectured to be a permutation of the positive integers.*

Conventions:
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`, taken
  as `sInf` of the admissible numbers (so it is `0` if there were none, which `main` excludes).
  "Shares a factor" means `gcd > 1`.
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a375889

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else if l = [1] then 3 else
    sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0) ∧
      m &&& l.getLastD 0 = min m (l.getLastD 0)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A375889: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a375889
