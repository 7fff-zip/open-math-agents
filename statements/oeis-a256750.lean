import Mathlib

/-!
# Orbits of the arithmetic derivative (OEIS A256750)

Source: https://oeis.org/A256750
Credit: @jarrettbranch

A256750 iterates the arithmetic derivative `n'` (A003415). The comments state: *Under iterations of
the arithmetic derivative, the orbit of some numbers ends in zero, and the orbit of all others (I
conjecture) reaches a number of the form m·p^p with prime p.*

Conventions:
* The arithmetic derivative is `n' = Σ_{p ∣ n} v_p(n) · n/p` (so `0' = 1' = 0` and `p' = 1` for
  primes `p`).
* `main` states the conjecture: for every `n`, some iterate is `0` or is divisible by `p^p` for a
  prime `p` (i.e. of the form `m · p^p`).
-/

namespace OMA.S_oeis_a256750

/-- The arithmetic derivative. -/
def D (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- The conjecture of A256750. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, D^[k] n = 0 ∨ ∃ p : ℕ, p.Prime ∧ p ^ p ∣ D^[k] n := by
  sorry

end OMA.S_oeis_a256750
