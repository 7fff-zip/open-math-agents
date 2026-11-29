import Mathlib

/-!
# OEIS A298904: primes reached by iterating prime factors of 2p - 1

Source: https://oeis.org/A298904
Credit: Sudharsan Rajendiran

A298904(n) is the number of distinct primes produced by starting with the `n`-th prime `p` and
repeatedly taking all prime factors of `2q - 1` for every prime `q` produced so far
(`a(n) = -1` if infinitely many primes are produced). It is conjectured (as for A305382) that
`a(n)` is finite for all `n`. We state: for every prime `p`, the set of primes reachable from `p`
is finite.

Conventions: `Step q r` means `r` is a prime factor of `2q - 1`; the primes produced from `p`
are those `r` with `Relation.ReflTransGen Step p r` (this includes `p` itself, matching
`a(1) = 3` for the set `{2, 3, 5}`).
-/

namespace OMA.S_oeis_a298904

/-- One step: `r` is a prime factor of `2q - 1`. -/
def Step (q r : ℕ) : Prop := r.Prime ∧ r ∣ 2 * q - 1

/-- The primes produced starting from `p`. -/
def Reach (p : ℕ) : Set ℕ := {r : ℕ | Relation.ReflTransGen Step p r}

theorem main : ∀ p : ℕ, p.Prime → (Reach p).Finite := by
  sorry

end OMA.S_oeis_a298904
