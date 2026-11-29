import Mathlib

/-!
# OEIS A309782: extend with the smallest unused integer beginning with the digit sum at the comma

Source: https://oeis.org/A309782
Credit: Sudharsan Rajendiran

A309782 starts `a(1) = 1`, `a(2) = 2`; each later term is the smallest positive integer not yet in
the sequence whose decimal representation begins with the decimal representation of the sum of
the two digits enclosing the last comma, i.e. the last digit of the second-to-last term plus the
first digit of the last term. The entry conjectures that the sequence is a permutation of the
positive integers. Since the terms are distinct by construction, we state that every positive
integer occurs.

Conventions: `tab k` is the list of the first `k + 2` terms; `a n` is the `n`-th term (offset 1).
A decimal representation `u` begins with `v` when the most-significant-first digit list of `v`
is a prefix of that of `u`.
-/

namespace OMA.S_oeis_a309782

/-- The decimal digits of `m`, most significant first. -/
def decDigits (m : ℕ) : List ℕ := (Nat.digits 10 m).reverse

/-- The next term after the list `l` of terms so far. -/
noncomputable def next (l : List ℕ) : ℕ :=
  let s := l.getD (l.length - 2) 0 % 10 + (decDigits (l.getD (l.length - 1) 0)).headD 0
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ decDigits s <+: decDigits m}

/-- The first `k + 2` terms. -/
noncomputable def tab : ℕ → List ℕ
  | 0 => [1, 2]
  | k + 1 => tab k ++ [next (tab k)]

/-- A309782(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (tab n).getD (n - 1) 0

theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a309782
