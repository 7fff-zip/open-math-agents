import Mathlib

/-!
# OEIS A350832: vertical two-digit primes between consecutive terms

Source: https://oeis.org/A350832
Credit: Sudharsan Rajendiran

A350832(n) is the least integer `> 9` not listed earlier whose first two digits together with the
last two digits of `a(n-1)` form two 2-digit primes when read vertically in the same direction;
`a(1) = 11`. Explicitly, if `b, c` are the last two digits of `a(n-1)` and `d, e` the first two
digits of `a(n)`, then either both `10b + d` and `10c + e`, or both `10d + b` and `10e + c`, are
primes `> 9`. The OEIS entry is tempted to conjecture that the
sequence contains all integers `> 10` which do not have `0` as second digit or as one of the last two
digits. We state this conjecture.

Conventions: as in the PARI program of the entry (and as forced by the data, e.g. `a(22) = 331`
rather than `330`), a candidate must also have nonzero tens and units digits; a number ending in
`0` or with tens digit `0` could never be followed by a further term. `terms n` is the list
`[a(1), ..., a(n+1)]` and `a` has offset 1. The definition reproduces the listed data (checked
numerically).
-/

namespace OMA.S_oeis_a350832

/-- The first two (most significant) decimal digits of `m`. -/
def firstTwo (m : ℕ) : ℕ × ℕ :=
  ((Nat.digits 10 m).reverse.getD 0 0, (Nat.digits 10 m).reverse.getD 1 0)

/-- `p` is a two-digit prime (a prime `> 9`, here always `< 100`). -/
def P (p : ℕ) : Prop := 9 < p ∧ p.Prime

/-- The vertical-primes condition between the previous term `x` and the candidate `m`. -/
def Adj (x m : ℕ) : Prop :=
  (P (10 * (x / 10 % 10) + (firstTwo m).1) ∧ P (10 * (x % 10) + (firstTwo m).2)) ∨
    (P (10 * (firstTwo m).1 + x / 10 % 10) ∧ P (10 * (firstTwo m).2 + x % 10))

/-- The list `[a(1), ..., a(n+1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [11]
  | n + 1 =>
    terms n ++ [sInf {m : ℕ | 9 < m ∧ m % 10 ≠ 0 ∧ m / 10 % 10 ≠ 0 ∧ m ∉ terms n ∧
      Adj ((terms n).getLastD 0) m}]

/-- A350832(n) (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

theorem main :
    ∀ m : ℕ, 10 < m → (firstTwo m).2 ≠ 0 → m / 10 % 10 ≠ 0 → m % 10 ≠ 0 →
      ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a350832
