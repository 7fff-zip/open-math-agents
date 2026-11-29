import Mathlib

/-!
# OEIS A281008

Least positive integer `k` with exactly `n` odd divisors greater than `sqrt(2 * k)`.

Source: https://oeis.org/A281008

OEIS conjecture (Omar E. Pol):
> Conjecture: a(n) is also the smallest number k having n pairs of equidistant subparts
> in the symmetric representation of sigma(k).
-/

namespace OMA.S_oeis_a281008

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

/-- OEIS A281008: least positive integer `k` with `n` odd divisors greater than `sqrt(2 * k)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ numOddDivisorsGtSqrt2 k = n}

/-- Least positive integer `k` having `n` pairs of equidistant subparts in `SRS(k)`. -/
noncomputable def a_srs (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ srsNumEquidistantSubpartPairs k = n}

/-- OEIS A281008 conjecture: for every `n : ℕ`, `a(n) = a_srs(n)`. -/
theorem main : ∀ n : ℕ, a n = a_srs n := by
  sorry

end OMA.S_oeis_a281008
