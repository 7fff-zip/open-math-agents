import Mathlib

/-!
# A216539: largest prime with no 3-term AP of primes ending with it

Source: https://oeis.org/A216539
Credit: @max-otc

Claim: 37 is the largest prime p such that there is no 3-term arithmetic progression of primes ending with p. This is the conjecture (via A216495) that a(3) = 37.
Conventions: an n-term progression ending at p is p - d*i for i < n with common difference d > 0. All terms must be prime. Natural subtraction truncates to 0, which is not prime, so it causes no spurious progressions.
Not stated here: the conjectured values a(n) for n ≥ 4.
-/

namespace OMA.S_oeis_a216539

/-- There is an n-term arithmetic progression of primes with positive difference ending with p. -/
def HasAP (n p : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ i < n, (p - d * i).Prime

/-- The primes p with no n-term arithmetic progression of primes ending with p. -/
def NoAPPrimes (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ¬ HasAP n p}

theorem main : IsGreatest (NoAPPrimes 3) 37 := by
  sorry

end OMA.S_oeis_a216539
