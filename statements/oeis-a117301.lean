import Mathlib

/-
# A117301: Hilliard conjecture on products of primes

The sequence is defined by a(n) = prime(n+3) * prime(n) - prime(n+1) *
prime(n+2).

Cino Hilliard conjectures that there are infinitely many elements of this
sequence whose absolute value is 12, and that the ratio of positive to
negative terms converges.

Numerically, the published initial terms are reproduced exactly, the
positive to negative ratios at n = 10^2, 10^3, 10^4 and 10^5 agree with the
values recorded in the OEIS entry, and there are 4259 indices n <= 5 * 10^6
with absolute value equal to 12.

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a117301

noncomputable def nthPrime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

noncomputable def hilliard (n : ℕ) : ℤ :=
  (nthPrime (n + 3) : ℤ) * (nthPrime n : ℤ) -
    (nthPrime (n + 1) : ℤ) * (nthPrime (n + 2) : ℤ)

theorem main :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (hilliard n = 12 ∨ hilliard n = -12)} := by
  sorry

end OMA.S_oeis_a117301
