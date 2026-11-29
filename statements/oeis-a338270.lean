import Mathlib

/-!
# OEIS A338270: primes p with p + (prevprime(p) + nextprime(p))/2 prime

Source: https://oeis.org/A338270
Credit: Sudharsan Rajendiran

A338270 lists the primes `p` such that the sum of `p` and the average of the primes immediately
before and after `p` is prime. The entry remarks (Robert Israel) that Dickson's conjecture implies
there are, for example, infinitely many primes `p` such that `p - 4` is the prime before `p`,
`p + 6` is the prime after `p`, and `2p + 1` is prime, and that these are members of the sequence.
We state this implication: Dickson's conjecture implies that the set of such `p` is infinite and
contained in A338270.

Conventions: `p` is in A338270 when there are primes `q < p < r` with no prime strictly between
`q` and `p` or between `p` and `r`, `q + r` even (so the average is an integer), and
`p + (q + r)/2` prime (this reproduces the listed data). Dickson's conjecture: for finitely many
linear forms `c_i n + b_i` with integers `c_i >= 1`, `b_i`, if no prime divides the product of the
forms for every integer `n`, then infinitely many naturals `n` make all forms positive primes.
-/

namespace OMA.S_oeis_a338270

/-- Membership in A338270. -/
def InSeq (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q < p ∧ p < r ∧
    (∀ m, q < m → m < p → ¬ m.Prime) ∧ (∀ m, p < m → m < r → ¬ m.Prime) ∧
    2 ∣ q + r ∧ (p + (q + r) / 2).Prime

/-- Primes `p` whose previous prime is `p - 4`, whose next prime is `p + 6`, and with `2p + 1`
prime. -/
def Special (p : ℕ) : Prop :=
  p.Prime ∧ 4 ≤ p ∧ (p - 4).Prime ∧ (p + 6).Prime ∧
    (∀ m, p - 4 < m → m < p → ¬ m.Prime) ∧ (∀ m, p < m → m < p + 6 → ¬ m.Prime) ∧
    (2 * p + 1).Prime

/-- Dickson's conjecture on simultaneous prime values of linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ n : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * n + b i)) →
      Set.Infinite {n : ℕ | ∀ i, 0 < c i * n + b i ∧ (c i * n + b i).natAbs.Prime}

theorem main :
    Dickson → Set.Infinite {p : ℕ | Special p} ∧ {p : ℕ | Special p} ⊆ {p : ℕ | InSeq p} := by
  sorry

end OMA.S_oeis_a338270
