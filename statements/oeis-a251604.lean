import Mathlib

/-!
# A conjectured permutation of the positive integers (OEIS A251604)

Source: https://oeis.org/A251604
Credit: @jarrettbranch

A251604: *a(n) = n if n <= 3, otherwise the smallest number not occurring earlier having at least one common factor with a(n-2)+a(n-1), but none with a(n-1).* It begins `1, 2, 3, 5, 4, 9, 13, 6, 19, 10, …`. The comments: *Conjectured to be a permutation of the positive integers.*

Conventions:
* A common factor means `gcd > 1`; `l.dropLast.getLastD 0` is `a(n-2)`.
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`: the
  first 3 terms are `1, …, 3`, and afterwards `next l` is the `sInf` of the admissible numbers
  (so it is `0` if there were none, which `main` excludes).
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a251604

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 3 then l.length + 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getLastD 0 + l.dropLast.getLastD 0) ∧ Nat.Coprime m (l.getLastD 0)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A251604: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a251604
