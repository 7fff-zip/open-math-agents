import Mathlib

/-!
# Fermat pseudoprimes of the form pq

Source: https://mathoverflow.net/questions/508896
Credit: @jarrettbranch

A composite `n` is a Fermat pseudoprime to base `a` if `a^{n-1} ≡ 1 (mod n)`. The first question:
*For any positive integer a > 1 and any sufficiently large prime p (depending on a), does there
always exist a prime q ≠ p such that pq is a pseudoprime to base a?* (For `a = 2` it is said to
hold for all odd primes `p ∉ {3, 5, 7, 13}`.)

Conventions:
* `main` states the affirmative answer to Question 1. (Question 2 is not formalized.)
-/

namespace OMA.S_mo_508896

/-- Question 1 of mo-508896, in the affirmative. -/
theorem main : ∀ a : ℕ, 1 < a → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P < p →
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ a ^ (p * q - 1) ≡ 1 [MOD p * q] := by
  sorry

end OMA.S_mo_508896
