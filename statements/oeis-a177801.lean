import Mathlib

/-!
# OEIS A177801: record lengths of chains of consecutive evil primes

Source: https://oeis.org/A177801
Credit: Sudharsan Rajendiran

A177801 lists the record lengths of chains of consecutive evil primes (primes whose binary
expansion has an even number of 1's). In contrast to the positive integers, where a chain of
consecutive evil numbers has length at most 2, the OEIS entry conjectures that for the sequence of
primes such lengths are not bounded. We state this: for every L there are L consecutive primes
that are all evil.

Conventions: the k-th prime (0-indexed) is `Nat.nth Nat.Prime k`; m is evil iff the sum of its
binary digits `(Nat.digits 2 m).sum` is even.
-/

namespace OMA.S_oeis_a177801

/-- m is evil: its binary expansion has an even number of 1's. -/
def Evil (m : ℕ) : Prop := Even (Nat.digits 2 m).sum

theorem main : ∀ L : ℕ, ∃ k : ℕ, ∀ i < L, Evil (Nat.nth Nat.Prime (k + i)) := by
  sorry

end OMA.S_oeis_a177801
