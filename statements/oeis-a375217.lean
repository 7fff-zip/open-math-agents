import Mathlib

/-!
# Primes of the form p^(2^k) + q^(2^k) (OEIS A375217)

Source: https://oeis.org/A375217
Credit: @jarrettbranch

A375217 lists the primes `p` such that `p^64 + 2^64` is prime. The comments: *It is conjectured that
solutions for p1^n + p2^n = p3 (where p1, p2, and p3 are all primes and n is a natural number) exist
only when n is itself a power of two ... and would have infinitely many solutions.*

Conventions:
* The first half (that `n` must be a power of two) is elementary: `x^m + y^m` is divisible by
  `x + y` for odd `m`. `main` states the substantive half: for every power of two `n = 2^k`, there
  are infinitely many pairs of primes `(p_1, p_2)` with `p_1^n + p_2^n` prime. (For `k = 0` this
  includes the twin prime conjecture, as one of `p_1, p_2` must be `2`.)
-/

namespace OMA.S_oeis_a375217

/-- The conjecture of A375217: infinitely many solutions for every power of two. -/
theorem main : ∀ k : ℕ, {pq : ℕ × ℕ | pq.1.Prime ∧ pq.2.Prime ∧
    (pq.1 ^ 2 ^ k + pq.2 ^ 2 ^ k).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a375217
