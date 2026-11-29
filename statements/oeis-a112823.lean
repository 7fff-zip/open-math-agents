import Mathlib

/-!
# A112823: Greatest p less than or equal to n with p and q both prime, p+q = 2n.

Source: https://oeis.org/A112823
Credit: @Aryan-Poonacha

The OEIS comment says that Goldbach's conjecture is necessary for the sequence
to be well defined. Its first index is 2. At each index the defining set
of eligible primes must have a greatest element.
-/

namespace OMA.S_oeis_a112823

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃ m : ℕ, IsGreatest
      {p : ℕ | p ≤ n ∧ p.Prime ∧ ∃ q : ℕ, q.Prime ∧ p + q = 2 * n} m) →
    ∀ N : ℕ, 2 < N → Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N := by
  sorry

end OMA.S_oeis_a112823
