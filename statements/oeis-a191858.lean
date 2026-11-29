import Mathlib

/-!
# A191858, comment (1): Legendre's conjecture

Source: https://oeis.org/A191858
Credit: @max-otc

The claim is that there are no primes strictly between 0^2 and 1^2, and that for every m > 0 there is a prime strictly between m^2 and (m+1)^2. This is Legendre's conjecture, and it is equivalent to a(1) = 0 for the sequence A191858.
Convention: 'between' is read as strictly between, with m a natural number.
Not stated here: the sequence A191858 itself and its later terms.
-/

namespace OMA.S_oeis_a191858

theorem main :
    (¬ ∃ p : ℕ, p.Prime ∧ 0 ^ 2 < p ∧ p < (0 + 1) ^ 2) ∧
    (∀ m : ℕ, 0 < m → ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2) := by
  sorry

end OMA.S_oeis_a191858
