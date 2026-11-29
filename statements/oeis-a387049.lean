import Mathlib

/-!
# Primes built from k and sopfr(k) (OEIS A387049)

Source: https://oeis.org/A387049
Credit: @jarrettbranch

A387049: *Numbers k such that both k + sopfr(k) and k^2 + sopfr(k)^2 are prime, where sopfr = A001414.* The comments: *Includes 2*p if p is a prime such that 3*p + 2 and 5 * p^2 + 4 * p + 4 are prime. The Generalized Bunyakowsky Conjecture implies there are infinitely many of these.*

Conventions:
* `sopfr(k)` is the sum of the prime factors of `k` with multiplicity, `Σ_p v_p(k) · p`.
* `main` states that the sequence is infinite (the expected consequence of the Generalized
  Bunyakovsky conjecture).
-/

namespace OMA.S_oeis_a387049

/-- The sum of prime factors with multiplicity, A001414. -/
def sopfr (k : ℕ) : ℕ := ∑ p ∈ k.primeFactors, k.factorization p * p

/-- A387049 is infinite. -/
theorem main : {k : ℕ | (k + sopfr k).Prime ∧ (k ^ 2 + sopfr k ^ 2).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a387049
