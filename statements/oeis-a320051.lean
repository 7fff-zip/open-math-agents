import Mathlib

/-!
# OEIS A320051

Square array read by antidiagonals upwards: `T(n, k)` is the `n`-th positive integer with
exactly `k` middle divisors (`n >= 1`, `k >= 0`), where a divisor `d` of `j` is a middle
divisor if `sqrt(j / 2) <= d < sqrt(2 * j)` (equivalently `j <= 2 * d^2` and `d^2 < 2 * j`).

Source: https://oeis.org/A320051

OEIS conjectures (Omar E. Pol):
> Conjecture 1: T(n,k) is also the n-th positive integer j with the property that the
> difference between the number of partitions of j into an odd number of consecutive parts
> and the number of partitions of j into an even number of consecutive parts is equal to k.
> Conjecture 2: T(n,k) is also the n-th positive integer j with the property that the
> symmetric representation of sigma(j) has width k on the main diagonal.
-/

namespace OMA.S_oeis_a320051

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

/-- OEIS A249223(`j`, `k`): width of the `k`-th leg of `SRS(j)`. -/
def srsLegWidth (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)

/-- Width of the symmetric representation of `sigma(j)` on the main diagonal (the last leg
`k = srsRowLen j`). -/
def srsDiagWidth (j : ℕ) : ℤ :=
  srsLegWidth j (srsRowLen j)

/-- Number of middle divisors of `j`, i.e. divisors `d | j` with `sqrt(j / 2) <= d < sqrt(2 * j)`
(equivalently `j <= 2 * d^2` and `d^2 < 2 * j`). -/
def numMiddleDivisors (j : ℕ) : ℕ :=
  (j.divisors.filter fun d => j ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * j).card

/-- Number of partitions of `j` into an odd number of consecutive positive integers. -/
def numConsecPartitionsOdd (j : ℕ) : ℕ :=
  ((Finset.Icc 1 j).filter fun k =>
    k % 2 = 1 ∧ ∃ a ∈ Finset.Icc 1 j, ∑ i ∈ Finset.range k, (a + i) = j).card

/-- Number of partitions of `j` into an even number of consecutive positive integers. -/
def numConsecPartitionsEven (j : ℕ) : ℕ :=
  ((Finset.Icc 1 j).filter fun k =>
    k % 2 = 0 ∧ ∃ a ∈ Finset.Icc 1 j, ∑ i ∈ Finset.range k, (a + i) = j).card

/-- OEIS A320051 `T(n, k)`: the `n`-th positive integer (`n >= 1`) with `k` middle divisors. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Nat.nth (fun j => 1 ≤ j ∧ numMiddleDivisors j = k) (n - 1)

/-- The `n`-th positive integer (`n >= 1`) for which the difference between the numbers of
partitions into odd and even numbers of consecutive positive parts equals `k`. -/
noncomputable def T_consec (n k : ℕ) : ℕ :=
  Nat.nth (fun j =>
    1 ≤ j ∧ (numConsecPartitionsOdd j : ℤ) - (numConsecPartitionsEven j : ℤ) = (k : ℤ)) (n - 1)

/-- The `n`-th positive integer (`n >= 1`) whose symmetric representation of `sigma(j)` has
width `k` on the main diagonal. -/
noncomputable def T_diag (n k : ℕ) : ℕ :=
  Nat.nth (fun j => 1 ≤ j ∧ srsDiagWidth j = (k : ℤ)) (n - 1)

/-- OEIS A320051 Conjectures 1 and 2: for every `n >= 1` and `k >= 0`, `T(n, k)` equals both
`T_consec(n, k)` and `T_diag(n, k)`. -/
theorem main :
    ∀ n k : ℕ, 1 ≤ n → T n k = T_consec n k ∧ T n k = T_diag n k := by
  sorry

end OMA.S_oeis_a320051
