import Mathlib

/-!
# Twin primes that stay twin when the leading digit is repeated (OEIS A347344)

Source: https://oeis.org/A347344
Credit: @jarrettbranch

A347344 lists the positive integers `k` such that `k` with its first (most significant) digit
repeated is prime. The comments: *Conjecture: the sequence contains infinitely many twin prime pairs
(k, k+2) such that (D(k), D(k+2)) is a twin prime pair, where D(x) = x with the most significant
digit repeated. The first such k is 659: both (659, 661) and (6659, 6661) are twin prime pairs.*

Conventions:
* `D x = d · 10^L + x`, where `L` is the number of decimal digits of `x` and `d` its leading digit
  (the last entry of the little-endian `Nat.digits 10 x`).
* `main` states that there are infinitely many `k` with `k, k + 2, D(k), D(k+2)` all prime.
-/

namespace OMA.S_oeis_a347344

/-- `x` with its most significant digit repeated. -/
def D (x : ℕ) : ℕ := (Nat.digits 10 x).getLastD 0 * 10 ^ (Nat.digits 10 x).length + x

/-- The conjecture of A347344. -/
theorem main : {k : ℕ | k.Prime ∧ (k + 2).Prime ∧ (D k).Prime ∧ (D (k + 2)).Prime}.Infinite := by
  sorry

end OMA.S_oeis_a347344
