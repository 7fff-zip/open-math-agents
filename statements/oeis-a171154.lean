import Mathlib

/-!
# OEIS A171154: Smallest prime beginning with the concatenation of the first n primes, descending

Source: https://oeis.org/A171154
Credit: Sudharsan Rajendiran

A171154(n) (offset 1) is the smallest prime whose decimal expansion begins with the concatenation
`prime(n) prime(n-1) ... prime(1)` of the first `n` primes in descending order. Writing
`a(n) = prime(n)...prime(1) R(n)`, the entry conjectures that `R(n) = 1` for infinitely many `n`;
we state this. (The other remark, that the sequence is infinite, i.e. that `a(n)` exists for every
`n`, is not stated.)

Conventions: `C n` is the concatenation, built by `C 0 = 0` and
`C (n+1) = prime(n+1) * 10^(number of digits of C n) + C n`, with `prime(k) = Nat.nth Nat.Prime (k-1)`.
A number `p` begins with `C n` iff `p = C n * 10^k + r` for some `k` and `r < 10^k`. `R(n) = 1`
means that the appended digit string is exactly `1`, i.e. `a(n) = 10 * C n + 1`.
-/

namespace OMA.S_oeis_a171154

/-- `C n`: the decimal concatenation `prime(n) prime(n-1) ... prime(1)` (`C 0 = 0`). -/
noncomputable def C : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.nth Nat.Prime n * 10 ^ (Nat.digits 10 (C n)).length + C n

/-- A171154(n): the smallest prime whose decimal expansion begins with `C n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∃ k r : ℕ, r < 10 ^ k ∧ p = C n * 10 ^ k + r}

theorem main : {n : ℕ | 1 ≤ n ∧ a n = 10 * C n + 1}.Infinite := by
  sorry

end OMA.S_oeis_a171154
