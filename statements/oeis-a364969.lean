import Mathlib

/-!
# OEIS A364969: does every positive integer appear?

Source: https://oeis.org/A364969
Credit: @Timochouk

A364969 is defined by `a(1) = 1` and, for `n ≥ 2`,
* `a(n) = a(a(n-1))` if `n` is even;
* `a(n)` is the number of times `a(n-1)` occurs among `a(1), …, a(n-1)` if `n` is odd.

It starts `1, 1, 2, 1, 3, 2, 2, 1, 4, 1, 5, 3, 2, 1, 6, …`. The entry records the conjecture

  all positive integers appear in the sequence.

Conventions. `pre n` is the list `[a(1), …, a(n)]`, built term by term exactly as in the
definition, and `a n` reads its `n`-th entry (offset `1`). In the even case the term `a(a(n-1))`
is the entry of index `a(n-1) - 1` of the list built so far. That entry is always defined,
because every term is between `1` and its own index. These definitions reproduce the first `34`
terms listed in the entry (checked by computer).

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_oeis_a364969

/-- `pre n = [a(1), …, a(n)]`. -/
def pre : ℕ → List ℕ
  | 0 => []
  | m + 1 =>
    let l := pre m
    if m = 0 then [1]
    else if (m + 1) % 2 = 0 then l ++ [l.getD (l.getLastD 0 - 1) 0]
    else l ++ [l.count (l.getLastD 0)]

/-- A364969(n), offset `1`. -/
def a (n : ℕ) : ℕ := (pre n).getD (n - 1) 0

/-- The conjecture of A364969: every positive integer is a term of the sequence. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧ a n = k := by
  sorry

end OMA.S_oeis_a364969
