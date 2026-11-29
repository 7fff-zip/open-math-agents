import Mathlib

/-!
# A069884: smallest nontrivial palindromic n-th perfect power with
distinct roots

Source: https://oeis.org/A069884
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the smallest nontrivial palindromic `n`-th
perfect power such that `a(n)^(1/n)` is different for different values
of `n` (i.e. the `n`-th root of `a(n)` has not already occurred as the
`j`-th root of `a(j)` for `j < n`).

Conjecture (verbatim in the entry): "sequence is bounded."

## Encoding

* `isPalPow m n`: `m > 1` is a base-`10` palindrome and a perfect
  `n`-th power `m = k ^ n`. For `n ≥ 1` and `m > 0` the root `k` is
  unique, so "the `n`-th root of `a(n)`" is well defined.
* `Spec a`: for every `n ≥ 2`, `a n` is the least `m` that is a
  palindromic `n`-th power whose root differs from the roots of all
  previous terms `a j`. Existence for every `n` is part of the
  conjectural content (only four terms are listed), so `main` posits a
  sequence satisfying the spec together with the stated conjecture:
  the sequence is bounded.
-/

namespace OMA.S_oeis_a069884

/-- `m` is a nontrivial palindromic `n`-th perfect power. -/
def isPalPow (m n : ℕ) : Prop :=
  1 < m ∧ (Nat.digits 10 m).Palindrome ∧ ∃ k : ℕ, m = k ^ n

/-- `a` is the greedy sequence of A069884: `a n` is the least
nontrivial palindromic `n`-th power whose `n`-th root `rk` differs
from the `j`-th root of every earlier term `a j`, `2 ≤ j < n`. -/
def Spec (a : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    IsLeast {m : ℕ | isPalPow m n ∧
        ∀ j : ℕ, 2 ≤ j → j < n → ∀ rk rj : ℕ, rk ^ n = m → rj ^ j = a j →
          rk ≠ rj}
      (a n)

/-- The conjecture in A069884: the sequence of smallest palindromic
`n`-th powers with pairwise distinct roots exists for all `n` and is
bounded. -/
theorem main :
    ∃ a : ℕ → ℕ, Spec a ∧ ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → a n ≤ C := by
  sorry

end OMA.S_oeis_a069884
