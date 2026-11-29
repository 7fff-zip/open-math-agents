import Mathlib

/-!
# A conjectured permutation of the positive integers (OEIS A255348)

Source: https://oeis.org/A255348
Credit: @jarrettbranch

A255348: *a(1)=1, a(2) = 2; for n > 2, a(n) is the smallest number not already used such that the set of prime divisors of one of the numbers {a(n-1), a(n)} is a subset of the set of prime divisors of the other.* It begins `1, 2, 4, 6, 3, 9, 12, 8, 10, 5, …`. The comments: *However, we conjecture that, as A064413, it is a permutation of the positive integers.*

Conventions:
* The sets of prime divisors are `Nat.primeFactors`.
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`: the
  first 2 terms are `1, …, 2`, and afterwards `next l` is the `sInf` of the admissible numbers
  (so it is `0` if there were none, which `main` excludes).
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a255348

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 2 then l.length + 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧ m.primeFactors ⊆ (l.getLastD 0).primeFactors ∨ (l.getLastD 0).primeFactors ⊆ m.primeFactors}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A255348: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a255348
