import Mathlib

/-!
# OEIS A210465: an analog of A195871 for primes congruent to 1 mod 3

Source: https://oeis.org/A210465
Credit: Sudharsan Rajendiran

Let `p_(3,1)(m)` be the `m`-th prime `≡ 1 (mod 3)`. A210465(n) (offset 2) is the smallest
`p_(3,1)(m)` such that the open interval `(p_(3,1)(m) n, p_(3,1)(m+1) n)` contains exactly one prime
`≡ 1 (mod 3)`. Vladimir Shevelev and Peter J. C. Moses conjectured (Jan 2013): (1) if `q` is the
least prime greater than `a(n)`, then `q - a(n) = 4` or `q - a(n) = 6`, and both cases occur for
infinitely many `n`; (2) if `q - a(n) = 4`, then `q` is the lesser of a pair of twin primes. We state
both, as a conjunction, for all `n ≥ 2` (the offset).

Conventions: `good p` means `p` is prime and `p % 3 = 1`; `nextGood p` is the least such prime
greater than `p`; `a n` is the least `good p` whose interval `(p n, (nextGood p) n)` contains exactly
one `good` number (as `sInf`); `nextPrime x` is the least prime greater than `x`.
-/

namespace OMA.S_oeis_a210465

/-- A prime congruent to `1` modulo `3`. -/
abbrev good (p : ℕ) : Prop := p.Prime ∧ p % 3 = 1

/-- The next prime `≡ 1 (mod 3)` after `p`. -/
noncomputable def nextGood (p : ℕ) : ℕ := sInf {q : ℕ | p < q ∧ good q}

/-- The least prime greater than `x`. -/
noncomputable def nextPrime (x : ℕ) : ℕ := sInf {q : ℕ | x < q ∧ q.Prime}

/-- A210465(n): the smallest prime `p ≡ 1 (mod 3)` such that the open interval
`(p n, (nextGood p) n)` contains exactly one prime `≡ 1 (mod 3)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {p : ℕ | good p ∧ ((Finset.Ioo (p * n) (nextGood p * n)).filter good).card = 1}

theorem main :
    (∀ n : ℕ, 2 ≤ n → nextPrime (a n) = a n + 4 ∨ nextPrime (a n) = a n + 6) ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧ nextPrime (a n) = a n + 4} ∧
      Set.Infinite {n : ℕ | 2 ≤ n ∧ nextPrime (a n) = a n + 6} ∧
      (∀ n : ℕ, 2 ≤ n → nextPrime (a n) = a n + 4 → (nextPrime (a n) + 2).Prime) := by
  sorry

end OMA.S_oeis_a210465
