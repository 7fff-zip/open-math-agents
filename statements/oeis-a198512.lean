import Mathlib

/-!
# OEIS A198512: half the difference between the factors of an odd squarefree semiprime

Source: https://oeis.org/A198512
Credit: Sudharsan Rajendiran

A198512(n) = (q - p)/2, where `p < q` are the prime factors of the `n`-th odd squarefree semiprime
`p q` (A046388: 15, 21, 33, 35, ...), offset 1. Clark Kimberling noted (Jan 21 2026) that if de
Polignac's conjecture is true then every positive integer occurs infinitely many times in this
sequence. We state this conditional claim.

Conventions: an odd squarefree semiprime is `N = p q` with primes `3 <= p < q`; its terms in
increasing order are `Nat.nth` of this predicate (index `n - 1` for offset 1), and for such `N`
the smaller factor is `Nat.minFac N`, so `a(n) = (N / p - p) / 2` with `p = Nat.minFac N`.
De Polignac's conjecture: for every `k >= 1` there are infinitely many primes `p` such that
`p + 2k` is the next prime after `p`.
-/

namespace OMA.S_oeis_a198512

/-- `N` is an odd squarefree semiprime (A046388). -/
def IsOddSqfreeSemiprime (N : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p < q ∧ N = p * q

/-- Half the difference between the prime factors of `N = p q`, `p < q`. -/
def halfDiff (N : ℕ) : ℕ := (N / N.minFac - N.minFac) / 2

/-- A198512(n) for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := halfDiff (Nat.nth IsOddSqfreeSemiprime (n - 1))

/-- De Polignac's conjecture: every positive even number is a gap between consecutive primes
infinitely often. -/
def DePolignac : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    Set.Infinite {p : ℕ | p.Prime ∧ (p + 2 * k).Prime ∧ ∀ r, p < r → r < p + 2 * k → ¬ r.Prime}

theorem main : DePolignac → ∀ m : ℕ, 1 ≤ m → Set.Infinite {n : ℕ | 1 ≤ n ∧ a n = m} := by
  sorry

end OMA.S_oeis_a198512
