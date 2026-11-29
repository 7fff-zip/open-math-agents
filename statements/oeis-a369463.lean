import Mathlib

/-!
# Numbers 12m - 1 not of the form pq + pr + qr (OEIS A369463)

Source: https://oeis.org/A369463
Credit: @jarrettbranch

A369463 lists the numbers of the form `12m - 1` with no representation as `pq + pr + qr` with
three odd primes `p ≤ q ≤ r`. It begins `11, 23, 35, 47, 59, 83, …`, and the comments ask: *Is this
a finite sequence, with the last term a(285) = 50688947 = (12*4224079)-1?*

Conventions:
* `m ≥ 1`, i.e. `n ≡ 11 (mod 12)`, `n > 0`. Odd primes are primes `≠ 2`; the order `p ≤ q ≤ r`
  does not affect representability, so it is dropped.
* `main` states that the sequence is finite. (The exact last term is not formalized.)
-/

namespace OMA.S_oeis_a369463

/-- A369463 is finite. -/
theorem main : {n : ℕ | n % 12 = 11 ∧ ¬ ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧
    r ≠ 2 ∧ n = p * q + p * r + q * r}.Finite := by
  sorry

end OMA.S_oeis_a369463
