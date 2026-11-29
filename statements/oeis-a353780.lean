import Mathlib

/-!
# A coprime, digit-avoiding permutation (OEIS A353780)

Source: https://oeis.org/A353780
Credit: @jarrettbranch

A353780: *a(1) = 1; for n > 1, a(n) is the smallest positive number that has not yet appeared that
is coprime to a(n-1), does not equal a(n-1)+1, and has no digit in common with a(n-1).* It begins
`1, 3, 2, 5, 4, 7, 6, 11, 8, 13, …`. The comments: *The sequence is conjectured to be a permutation
of the positive integers.*

Conventions:
* `pre n` is the list of the first `n` terms; `next l` is the next term after the list `l`, taken
  as `sInf` of the admissible numbers (so it is `0` if there were none, which `main` excludes).
  Digits are decimal (`Nat.digits 10`).
* `a n = next (pre n)` is the term `a(n+1)` (indices shifted to start at `0`).
* Permutation of the positive integers: all terms positive, injective, and every positive integer
  occurs.
-/

namespace OMA.S_oeis_a353780

/-- The next term after the terms `l`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  if l = [] then 1 else
    sInf {m | 0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.getLastD 0) ∧ m ≠ l.getLastD 0 + 1 ∧
      ∀ d ∈ Nat.digits 10 m, d ∉ Nat.digits 10 (l.getLastD 0)}

/-- The first `n` terms. -/
noncomputable def pre : ℕ → List ℕ
  | 0 => []
  | n + 1 => pre n ++ [next (pre n)]

/-- The sequence, indexed from `0`. -/
noncomputable def a (n : ℕ) : ℕ := next (pre n)

/-- The conjecture of A353780: the sequence is a permutation of the positive integers. -/
theorem main : (∀ n, 0 < a n) ∧ Function.Injective a ∧ ∀ m, 0 < m → ∃ n, a n = m := by
  sorry

end OMA.S_oeis_a353780
