import Mathlib

/-!
# A permutation matching the number of prime factors of a sum (OEIS A355702)

Source: https://oeis.org/A355702
Credit: @jarrettbranch

A355702: *a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number that has not yet
appeared that has the same number of prime divisors as the sum a(n-2) + a(n-1).* It begins
`1, 2, 3, 5, 8, 7, 4, 11, 6, 13, …`. The comments: *The sequence is conjectured to be a permutation
of the positive integers.*

Conventions:
* Prime divisors are counted with multiplicity (`Ω`, `primeFactorsList.length`); this is the
  reading that reproduces the data (e.g. `a(4) = 5`, not `4`).
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`, taken
  as `sInf` of the admissible numbers (so it is `0` if there were none, which `main` excludes).
  `l.reverse.take 2` gives the last two terms.
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a355702

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else if l = [1] then 2 else
    sInf {m | 0 < m ∧ m ∉ l ∧
      m.primeFactorsList.length = ((l.reverse.take 2).sum).primeFactorsList.length}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A355702: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a355702
