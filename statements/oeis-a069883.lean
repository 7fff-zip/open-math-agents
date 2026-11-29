import Mathlib

/-!
# A069883: is the least palindromic n-th power bounded?

Source: https://oeis.org/A069883
Credit: @R-Dson

`a(n)` is the smallest nontrivial palindromic n-th perfect power, with `a(n) > 1` for `n > 1`.
Conjecture: the sequence is bounded.

Conventions.
- An n-th power is a number `m ^ n` for some natural number `m`, and a palindrome is a number
  whose decimal digits read the same backwards.
- `a(n)` is the infimum in `ℕ` of the set of palindromic n-th powers that are greater than `1`;
  for `n = 1` the least positive palindromic first power, `1`, is allowed as well, so
  `a(1) = 1`.
- The sequence is bounded when some natural number is at least every `a(n)` with `n ≥ 1`. The
  offset of the entry is `1`.
- Terms of the entry: 1, 4, 8, 14641 (which is `11 ^ 4`).
-/

namespace OMA.S_oeis_a069883

/-- `k` is a palindromic n-th power: `k = m ^ n` for some `m`, and its decimal digits read the
same backwards. -/
def IsPalindromicPower (n k : ℕ) : Prop := (Nat.digits 10 k).Palindrome ∧ ∃ m : ℕ, k = m ^ n

/-- Smallest palindromic n-th power greater than `1` (for `n = 1`, the least positive
palindromic power), or `0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | IsPalindromicPower n k ∧ (1 < k ∨ (n = 1 ∧ k = 1))}

theorem main : ∃ C : ℕ, ∀ n : ℕ, 0 < n → a n ≤ C := by
  sorry

end OMA.S_oeis_a069883
