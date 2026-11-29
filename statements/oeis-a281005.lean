import Mathlib

/-!
# OEIS A281005

Numbers `n` having at least one odd divisor greater than `sqrt(2 * n)`.

Source: https://oeis.org/A281005

OEIS conjectures (Omar E. Pol):
> Conjecture 1: also numbers n such that the symmetric representation of sigma(n) has at
> least one pair of equidistant subparts.
> Conjecture 2: the number of pairs of equidistant subparts in the symmetric representation
> of sigma(k) equals the number of odd divisors of k greater than sqrt(2*k), with k >= 1.
-/

namespace OMA.S_oeis_a281005

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def srsRowLen (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A237048(`j`, `i`): `1` if `i` is odd and `i | j`, or `i` is even and `i | (j - i / 2)`;
otherwise `0`. -/
def a237048 (j i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ j then 1 else 0
  else
    if i ∣ (j - i / 2) then 1 else 0

/-- Number of pairs of equidistant subparts in the symmetric representation of `sigma(k)`:
each even index `i` (`1 <= i <= srsRowLen k`) with `a237048 k i = 1` decreases the width of
`SRS(k)` by `1` strictly before the main diagonal, closing one off-diagonal subpart in the
left half and its equidistant twin in the right half. -/
def srsNumEquidistantSubpartPairs (k : ℕ) : ℕ :=
  ((Finset.Icc 1 (srsRowLen k)).filter fun i => i % 2 = 0 ∧ a237048 k i = 1).card

/-- Number of odd divisors `d` of `k` strictly greater than `sqrt(2 * k)`
(equivalently `2 * k < d^2`). -/
def numOddDivisorsGtSqrt2 (k : ℕ) : ℕ :=
  (k.divisors.filter fun d => d % 2 = 1 ∧ 2 * k < d ^ 2).card

/-- OEIS A281005 Conjectures 1 and 2: for every positive integer `k`, the number of pairs
of equidistant subparts in `SRS(k)` equals the number of odd divisors of `k` greater than
`sqrt(2 * k)` (and in particular is positive iff `k` has at least one such odd divisor). -/
theorem main :
    ∀ k : ℕ, 1 ≤ k →
      srsNumEquidistantSubpartPairs k = numOddDivisorsGtSqrt2 k ∧
      (1 ≤ numOddDivisorsGtSqrt2 k ↔ 1 ≤ srsNumEquidistantSubpartPairs k) := by
  sorry

end OMA.S_oeis_a281005
