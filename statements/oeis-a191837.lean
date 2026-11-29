import Mathlib

/-!
# OEIS A191837: least even number that is a sum of 2n Goldbach-partner primes

Source: https://oeis.org/A191837
Credit: Sudharsan Rajendiran

A191837(n) (offset 2) is the least even number `m` which can be written as a sum of `2n` primes
`p(1) < ... < p(2n) < m/2` such that `m - p(i)` is also prime for `i = 1, ..., 2n`. The entry
conjectures that for all terms, a(n) - 1 is in A014092 (numbers that are not the sum of two primes)
and a(n) + 1 is in A007921 (numbers that are not the difference of two primes). We state both for
every `n ≥ 2`.

Conventions: the `2n` distinct primes form a `Finset` of card `2n`; `p < m/2` is written `2 * p < m`.
`a n` is the `sInf` of the set of such even `m`. Being a difference of two primes means `q - p = x` with
primes `p < q`, written `p + x = q`. The definition reproduces a(2..9) = 48, 108, 204, 324, 624, 630,
1050, 1320 (checked numerically).
-/

namespace OMA.S_oeis_a191837

/-- `m` is a sum of `2n` distinct primes `p < m/2` with `m - p` prime. -/
def Rep (n m : ℕ) : Prop :=
  ∃ s : Finset ℕ, s.card = 2 * n ∧ (∀ p ∈ s, p.Prime ∧ 2 * p < m ∧ (m - p).Prime) ∧
    ∑ p ∈ s, p = m

/-- A191837(n): the least even `m` with `Rep n m`. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | Even m ∧ Rep n m}

/-- A014092 membership: `x` is not the sum of two primes. -/
def NotSumTwoPrimes (x : ℕ) : Prop := ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = x

/-- A007921 membership: `x` is not the difference of two primes. -/
def NotDiffTwoPrimes (x : ℕ) : Prop := ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + x = q

theorem main : ∀ n : ℕ, 2 ≤ n → NotSumTwoPrimes (a n - 1) ∧ NotDiffTwoPrimes (a n + 1) := by
  sorry

end OMA.S_oeis_a191837
