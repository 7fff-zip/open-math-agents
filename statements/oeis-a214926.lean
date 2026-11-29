import Mathlib

/-!
# OEIS A214926: Prime count between Ramanujan primes bounding maximal gap primes

Source: https://oeis.org/A214926
Credit: Sudharsan Rajendiran

A214926(n) = A214925(n) - A214924(n) = `pi(A214757(n)) - pi(A214756(n))`, where for the `n`-th
maximal prime gap with lower end `p = A002386(n)` and upper end `q = A000101(n)` (the next prime),
A214756(n) is the largest Ramanujan prime `≤ p` and A214757(n) is the smallest Ramanujan prime
`≥ q`. The entry conjectures that `a(n) > 1` for every `n > 0`. We state: for every prime `p`
starting a record (maximal) gap, `pi(hi) - pi(lo) > 1`.

Conventions: the `k`-th Ramanujan prime (`k ≥ 1`) is the least `a` such that
`k ≤ pi(x) - pi(x/2)` for all `x ≥ a`; testing natural `x` suffices since `pi(x) - pi(x/2)` only
changes at integers, and `x / 2` is floor division. A record gap prime is a prime `p` whose gap
`nextPrime p - p` exceeds the gap of every smaller prime. The definitions reproduce the listed data of
A214926 for the first 15 maximal gaps (checked numerically).
-/

namespace OMA.S_oeis_a214926

/-- The `k`-th Ramanujan prime (for `k ≥ 1`). -/
noncomputable def ramanujan (k : ℕ) : ℕ :=
  sInf {a : ℕ | ∀ x : ℕ, a ≤ x → k ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}

/-- `r` is a Ramanujan prime. -/
def IsRamanujan (r : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ ramanujan k = r

/-- The least prime greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ := sInf {q : ℕ | q.Prime ∧ p < q}

/-- `p` is the lower end of a maximal prime gap (A002386). -/
def IsRecordGap (p : ℕ) : Prop :=
  p.Prime ∧ ∀ p' : ℕ, p'.Prime → p' < p → nextPrime p' - p' < nextPrime p - p

/-- A214756: the largest Ramanujan prime `≤ p`. -/
noncomputable def lo (p : ℕ) : ℕ := sSup {r : ℕ | IsRamanujan r ∧ r ≤ p}

/-- A214757: the smallest Ramanujan prime `≥ nextPrime p`. -/
noncomputable def hi (p : ℕ) : ℕ := sInf {r : ℕ | IsRamanujan r ∧ nextPrime p ≤ r}

theorem main : ∀ p : ℕ, IsRecordGap p →
    1 < Nat.primeCounting (hi p) - Nat.primeCounting (lo p) := by
  sorry

end OMA.S_oeis_a214926
