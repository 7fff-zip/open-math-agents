import Mathlib

/-!
# A conjectured permutation of the positive integers (OEIS A257862)

Source: https://oeis.org/A257862
Credit: @jarrettbranch

A257862: *a(n) = n if n <= 3, otherwise a(n) is the smallest number not already used and relatively prime to a(n-1) such that the set of prime divisors of one of the numbers {a(n-2), a(n)} is a subset of the set of prime divisors of the other.* It begins `1, 2, 3, 4, 9, 8, 15, 14, 5, 7, …`. The comments: *However, we conjecture that, as with A098550, this is a permutation of the positive integers.*

Conventions:
* The sets of prime divisors are `Nat.primeFactors`; `l.dropLast.getLastD 0` is `a(n-2)`.
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`: the
  first 3 terms are `1, …, 3`, and afterwards `next l` is the `sInf` of the admissible numbers
  (so it is `0` if there were none, which `main` excludes).
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a257862

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 3 then l.length + 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.getLastD 0) ∧ (m.primeFactors ⊆ (l.dropLast.getLastD 0).primeFactors ∨
        (l.dropLast.getLastD 0).primeFactors ⊆ m.primeFactors)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A257862: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a257862
