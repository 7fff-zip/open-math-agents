import Mathlib

/-!
# OEIS A338486

Numbers `n` whose symmetric representation of `sigma(n)` consists of 3 regions with maximum
width 2, specifically the sequence `b(k) = 5 * 3^k` (`k >= 1`) in the first row of its table.

Source: https://oeis.org/A338486

OEIS conjecture (Hartmut F. W. Hoft):
> Conjecture: The combined extent of these sections [width-2 sections in `SRS(b(k))`] in
> `sigma(b(k))` is `2 * 3^(k - 1) - 1 = A048473(k - 1)`, `k >= 1`.
-/

namespace OMA.S_oeis_a338486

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

/-- The left half (length `j`) of the full width list of `SRS(j)` (OEIS A249351). -/
def srsWidthsHalf (j : ℕ) : List ℤ :=
  ((List.range (srsRowLen j)).map fun idx =>
    let k := idx + 1
    List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten

/-- The full palindromic width list (length `2 * j - 1`) of `SRS(j)` (OEIS A249351). -/
def srsWidthsFull (j : ℕ) : List ℤ :=
  let h := srsWidthsHalf j
  h ++ h.reverse.tail

/-- Combined extent (total number of slices of width 2) of the width-2 sections in the
symmetric representation of `sigma(n)`. -/
def srsWidthTwoExtent (n : ℕ) : ℕ :=
  ((srsWidthsFull n).filter (· == 2)).length

/-- OEIS A338486 conjecture (Hoft): for `b(k) = 5 * 3^k` (`k >= 1`), the combined extent of the
width-2 sections in the symmetric representation of `sigma(5 * 3^k)` equals `2 * 3^(k - 1) - 1`
(OEIS A048473(k - 1)). -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → srsWidthTwoExtent (5 * 3 ^ k) = 2 * 3 ^ (k - 1) - 1 := by
  sorry

end OMA.S_oeis_a338486
