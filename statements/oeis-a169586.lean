import Mathlib

/-!
# Primes producing primes in a cubic polynomial

Source: https://oeis.org/A169586
Credit: @stoyanov-x

The source lists primes `p` for which `100 * p^3 + 27` is also prime and
conjectures that there are infinitely many such primes.
-/

namespace OMA.S_oeis_a169586

/-- **OEIS A169586 conjecture.** Infinitely many primes `p` have
`100 * p^3 + 27` prime. -/
theorem main :
    Set.Infinite {p : ℕ | p.Prime ∧ (100 * p ^ 3 + 27).Prime} := by
  sorry

end OMA.S_oeis_a169586
