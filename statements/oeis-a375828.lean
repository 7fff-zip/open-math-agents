import Mathlib

/-!
# A bitwise permutation driven by primality (OEIS A375828)

Source: https://oeis.org/A375828
Credit: @jarrettbranch

A375828: *a(1) = 1; for n > 1, a(n) is the smallest unused positive number such that
(a(n-1) AND a(n)) = a(n-1) if a(n-1) is prime, otherwise (a(n-1) AND a(n)) = 0, where AND is the
binary AND operation.* It begins `1, 2, 3, 7, 15, 16, 4, 8, 5, 13, …`. The comments: *The sequence
is conjectured to be a permutation of the positive integers.*

Conventions:
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`, taken
  as `sInf` of the admissible numbers (so it is `0` if there were none, which `main` excludes).
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a375828

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧
      l.getLastD 0 &&& m = (if (l.getLastD 0).Prime then l.getLastD 0 else 0)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A375828: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a375828
