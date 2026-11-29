import Mathlib

/-!
# OEIS A280849

Square array `T(j, k)` read by antidiagonals upwards, in which column `k` (`k >= 0`)
lists the positive integers `n` having `k` odd divisors greater than `sqrt(2 * n)` (`j >= 1`).

Source: https://oeis.org/A280849

OEIS conjecture (Omar E. Pol):
> Conjecture: column k lists also the numbers n having k pairs of equidistant subparts
> in the symmetric representation of sigma(n).
-/

namespace OMA.S_oeis_a280849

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

/-- OEIS A280849 `T(j, k)`: the `j`-th positive integer (`j >= 1`) having `k` odd divisors
greater than `sqrt(2 * n)`. -/
noncomputable def T (j k : ℕ) : ℕ :=
  Nat.nth (fun n => 1 ≤ n ∧ numOddDivisorsGtSqrt2 n = k) (j - 1)

/-- The `j`-th positive integer (`j >= 1`) having `k` pairs of equidistant subparts in the
symmetric representation of `sigma(n)`. -/
noncomputable def T_srs (j k : ℕ) : ℕ :=
  Nat.nth (fun n => 1 ≤ n ∧ srsNumEquidistantSubpartPairs n = k) (j - 1)

/-- OEIS A280849 conjecture: for every `j >= 1` and `k >= 0`, `T(j, k) = T_srs(j, k)`. -/
theorem main : ∀ j k : ℕ, 1 ≤ j → T j k = T_srs j k := by
  sorry

end OMA.S_oeis_a280849
