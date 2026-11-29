import Mathlib

/-
# A065382: At least one prime between consecutive triangular numbers

The entry counts the primes strictly above T(n) = n * (n + 1) / 2 and at
most T(n + 1) = (n + 1) * (n + 2) / 2.  Its comment cites the weaker
Legendre conjecture (a prime between n^2 and (n + 1)^2), and the open
question behind this sequence is that the count is positive for every
n >= 1, i.e. that each gap between consecutive triangular numbers
contains a prime.

Numerically, a deterministic sieve reproduces the published b-file
b065382.txt for n = 1..10000 term by term (10000 of 10000 values, with
no zero entry).

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a065382

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ p : ℕ, Nat.Prime p ∧ n * (n + 1) / 2 < p ∧
        p ≤ (n + 1) * (n + 2) / 2 := by
  sorry

end OMA.S_oeis_a065382
