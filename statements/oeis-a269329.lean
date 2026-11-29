import Mathlib

/-!
# Goldbach and Levy with distinct primes (OEIS A269329)

Source: https://oeis.org/A269329
Credit: @jarrettbranch

A269329 counts the representations of `n` as `p + q` (even `n`) or `2p' + q'` (odd `n`) with two
distinct primes. The comments: *This sequence combines Levy's conjecture for odd positive numbers
with the Goldbach conjecture for even positive numbers and strenghtens both by restricting the prime
pairs to be distinct. I.e., every positive integer n > 6 is the sum of two distinct primes p and q
such that for n even, it is of the form n = p + q and for n odd, it is of the form n = 2p' + q'.*

Conventions:
* `main` states the conjecture: `a(n) > 0` for every `n > 6`. (Checked for `n < 2·10^4`.)
-/

namespace OMA.S_oeis_a269329

/-- The conjecture of A269329. -/
theorem main : ∀ n : ℕ, 6 < n →
    (Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p + q) ∧
    (Odd n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = 2 * p + q) := by
  sorry

end OMA.S_oeis_a269329
