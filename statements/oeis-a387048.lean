import Mathlib

/-!
# Primes built from k and sopfr(k) (OEIS A387048)

Source: https://oeis.org/A387048
Credit: @jarrettbranch

A387048: *Numbers k such that k^2 + sopfr(k)^2 is prime, where sopfr = A001414.* The comments: *Includes 2*p where p is a prime such that 5 * p^2 + 4 * p + 4 is prime. The Generalized Bunyakowsky Conjecture implies there are infinitely many of these.*

Conventions:
* `sopfr(k)` is the sum of the prime factors of `k` with multiplicity, `Σ_p v_p(k) · p`.
* `main` states that the sequence is infinite (the expected consequence of the Generalized
  Bunyakovsky conjecture).
-/

namespace OMA.S_oeis_a387048

/-- The sum of prime factors with multiplicity, A001414. -/
def sopfr (k : ℕ) : ℕ := ∑ p ∈ k.primeFactors, k.factorization p * p

/-- A387048 is infinite. -/
theorem main : {k : ℕ | (k ^ 2 + sopfr k ^ 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a387048
