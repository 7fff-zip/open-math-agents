import Mathlib

/-!
# OEIS A090866: Primes p == 1 (mod 4) such that (p-1)/4 is prime

Source: https://oeis.org/A090866
Credit: Sudharsan Rajendiran

A090866 lists the primes `p ≡ 1 (mod 4)` such that `(p - 1)/4` is prime. Jonathan Sondow remarked
(Feb 04 2013) that, since Chebyshev showed that 2 is a primitive root of every prime `p = 4q + 1`
with `q` prime, if this sequence is infinite then Artin's conjecture holds for `n = 2`: 2 is a
primitive root of infinitely many primes. We state this implication exactly as given.

Conventions: 2 is a primitive root modulo the prime `q` when `orderOf (2 : ZMod q) = q - 1`.
-/

namespace OMA.S_oeis_a090866

/-- Membership in A090866: `p` is a prime, `p ≡ 1 (mod 4)` and `(p - 1)/4` is prime. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ p % 4 = 1 ∧ ((p - 1) / 4).Prime

theorem main :
    Set.Infinite {p : ℕ | IsTerm p} →
      Set.Infinite {q : ℕ | q.Prime ∧ orderOf (2 : ZMod q) = q - 1} := by
  sorry

end OMA.S_oeis_a090866
