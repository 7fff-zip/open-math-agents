import Mathlib

/-!
# Primes p with all prime factors of p + 2 congruent to -1 mod 4

Source: arXiv:2401.00270
Credit: @jarrettbranch

Motivated by automorphism groups of pseudo-real Riemann surfaces, *Bujalance, Cirre and Conder have
conjectured that there are infinitely many primes p such that p + 2 has all its prime factors
q ≡ -1 mod (4).* (The paper proves the corresponding count for integers and gives a Hardy–Littlewood
type asymptotic conjecture for the primes, not formalized here.)

Conventions:
* `main` states the Bujalance–Cirre–Conder conjecture.
-/

namespace OMA.S_arxiv_2401_00270

/-- Infinitely many primes `p` with every prime factor of `p + 2` congruent to `3 mod 4`. -/
theorem main : {p : ℕ | p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3}.Infinite := by
  sorry

end OMA.S_arxiv_2401_00270
