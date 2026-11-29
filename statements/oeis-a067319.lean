import Mathlib

/-!
# OEIS A067319: numbers n such that phi(n)^phi(n)+1 is prime

Source: https://oeis.org/A067319
Credit: Sudharsan Rajendiran

A067319 lists the numbers `n >= 1` such that `phi(n)^phi(n) + 1` is prime; the known terms are
1, 2, 3, 4, 5, 6, 8, 10, 12. The entry states that if the list of Fermat primes (A019434) is
complete, i.e. there are no Fermat primes `2^(2^k) + 1` beyond `k = 4`, then this sequence is
complete (argument by Dean Hickerson, Feb 11 2002). We state exactly this conditional claim.

Conventions: `phi` is `Nat.totient`; the sequence is the set of positive `n` with
`(phi n)^(phi n) + 1` prime (`n = 0` is excluded since the offset is 1); completeness of the Fermat
primes is `∀ k, (2^(2^k) + 1).Prime → k ≤ 4`.
-/

namespace OMA.S_oeis_a067319

/-- The terms of A067319: positive `n` with `phi(n)^phi(n) + 1` prime. -/
def S : Set ℕ := {n | 0 < n ∧ (n.totient ^ n.totient + 1).Prime}

theorem main :
    (∀ k : ℕ, (2 ^ (2 ^ k) + 1).Prime → k ≤ 4) →
      S = {1, 2, 3, 4, 5, 6, 8, 10, 12} := by
  sorry

end OMA.S_oeis_a067319
