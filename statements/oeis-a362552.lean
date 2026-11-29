import Mathlib

/-!
# A conjectured permutation of the positive integers (OEIS A362552)

Source: https://oeis.org/A362552
Credit: @jarrettbranch

A362552: *a(n) = n for n <= 2. For n > 2, a(n) is the least novel k (with rad(k) != rad(a(n-1))) such that k shares a nontrivial divisor with one of a(n-1), a(n-2), but not with the other.* It begins `1, 2, 6, 3, 4, 9, 8, 10, 5, 12, …`. The comments: *Conjectured to be a permutation of the positive integers in which the primes appear in natural order.*

Conventions:
* `rad(k) = rad(j)` exactly when `k` and `j` have the same prime factors, so the condition is stated with `Nat.primeFactors`; sharing a nontrivial divisor means `gcd > 1`; `l.dropLast.getLastD 0` is `a(n-2)`. (The order of the primes is not formalized.)
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`: the
  first 2 terms are `1, …, 2`, and afterwards `next l` is the `sInf` of the admissible numbers
  (so it is `0` if there were none, which `main` excludes).
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a362552

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l.length < 2 then l.length + 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧ m.primeFactors ≠ (l.getLastD 0).primeFactors ∧
      (1 < Nat.gcd m (l.getLastD 0) ↔ ¬ 1 < Nat.gcd m (l.dropLast.getLastD 0))}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A362552: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a362552
