import Mathlib

/-!
# Legendre's conjecture (suggested by OEIS A279931)

Source: https://oeis.org/A279931

Credit: @max-otc

The claim is Legendre's conjecture, as quoted in the comment on A279931: for every n > 0 there is a prime strictly between n^2 and (n+1)^2.
Conventions: n ranges over positive natural numbers, and 'between' means the open interval, which agrees with the closed one since n^2 is not prime for n ≥ 2 and (n+1)^2 is never prime. For n = 1, 2 is a prime between 1 and 4.
Not stated here: the sequence A279931 itself, which is only the motivation.
-/

namespace OMA.S_oeis_a279931

theorem main : ∀ n : ℕ, 0 < n → ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2 := by
  sorry

end OMA.S_oeis_a279931
