import Mathlib

/-!
# OEIS A368945

`a(n)` is the length of the central extent of width `0` for the symmetric representation
of `sigma`, `SRS(n)`, when `SRS(n)` has an even number of parts (equivalently width `0`
on the main diagonal), and `0` otherwise.

In the full palindromic width list `srsWidthsFull n = h ++ h.reverse.tail` (where
`h = srsWidthsHalf n`), if `h` ends with `z >= 1` trailing zeros, the central zero block
has `2 * z - 1` entries (`2 * (z - 1)` unit Dyck path steps between the two parts adjacent
to the diagonal).

Source: https://oeis.org/A368945

OEIS conjecture (Hartmut F. W. Hoft):
> Conjecture: Every nonnegative even number occurs in this sequence.
-/

namespace OMA.S_oeis_a368945

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def srsRowLen (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A235791(`j`, `k`) = `ceil((j + 1) / k - (k + 1) / 2)` for `1 <= k <= srsRowLen j`,
and `0` otherwise. -/
def srsLegTail (j k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k * (k + 1) ≤ 2 * j then
    (2 * (j + 1) - k * (k + 1) + 2 * k - 1) / (2 * k)
  else
    0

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

/-- The left half (length `j`) of the full width list of `SRS(j)` (OEIS A249351),
repeating each leg width `srsLegWidth j k` by its leg length `srsLegTail j k - srsLegTail j (k + 1)`. -/
def srsWidthsHalf (j : ℕ) : List ℤ :=
  ((List.range (srsRowLen j)).map fun idx =>
    let k := idx + 1
    List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten

/-- Number of trailing zeros at the diagonal end of `srsWidthsHalf n`. -/
def centralHalfZeros (n : ℕ) : ℕ :=
  ((srsWidthsHalf n).reverse.takeWhile (· = 0)).length

/-- OEIS A368945: length of the central extent of width `0` in `SRS(n)` (`2 * (z - 1)` when
`SRS(n)` has width `0` on the diagonal with `z >= 1` trailing zeros in `srsWidthsHalf n`,
and `0` otherwise). -/
def a368945 (n : ℕ) : ℕ :=
  if centralHalfZeros n = 0 then 0 else 2 * (centralHalfZeros n - 1)

/-- OEIS A368945 conjecture: every nonnegative even number occurs in `a368945`. -/
theorem main : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ a368945 n = 2 * k := by
  sorry

end OMA.S_oeis_a368945
