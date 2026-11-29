import Mathlib

/-!
# OEIS A338488

Numbers `n` whose symmetric representation of `sigma(n)` (OEIS A237270 / A249351) has
a maximum width of `2` that occurs in exactly one maximal contiguous extent (at the
main diagonal).

Source: https://oeis.org/A338488

OEIS conjecture (Hartmut F. W. Hoft):
> Conjecture: For every odd number 2k-1 there is an even number n in this sequence whose
> symmetric representation of sigma(n) has 2k-1 regions.
-/

namespace OMA.S_oeis_a338488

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

/-- The full palindromic width list (length `2 * j - 1`) of `SRS(j)` (OEIS A249351). -/
def srsWidthsFull (j : ℕ) : List ℤ :=
  let h := srsWidthsHalf j
  h ++ h.reverse.tail

/-- Count the number of maximal contiguous runs of strictly positive entries in a list. -/
def countPosRunsAux (inRun : Bool) : List ℤ → ℕ
  | [] => 0
  | x :: xs =>
      if 0 < x then
        (if inRun then 0 else 1) + countPosRunsAux true xs
      else
        countPosRunsAux false xs

/-- Number of parts in the symmetric representation of `sigma(j)` (OEIS A237271). -/
def srsNumParts (j : ℕ) : ℕ :=
  countPosRunsAux false (srsWidthsFull j)

/-- Sorted list of positive divisors of `j`. -/
def sortedDivisors (j : ℕ) : List ℕ :=
  (List.range (j + 1)).filter fun d => 1 ≤ d ∧ d ∣ j

/-- Number of maximal 2-dense sublists of the sorted divisors of `j` (OEIS A174973):
`1` plus the number of consecutive divisor pairs `(d_i, d_{i+1})` with `d_{i+1} > 2 * d_i`. -/
def countDenseGaps : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if 2 * a < b then 1 else 0) + countDenseGaps (b :: rest)

/-- Number of 2-dense sublists of positive divisors of `j`. -/
def numTwoDenseSublists (j : ℕ) : ℕ :=
  if j = 0 then 0 else 1 + countDenseGaps (sortedDivisors j)

/-- Count the number of maximal contiguous runs equal to `target` in a list. -/
def countValRunsAux (target : ℤ) (inRun : Bool) : List ℤ → ℕ
  | [] => 0
  | x :: xs =>
      if x = target then
        (if inRun then 0 else 1) + countValRunsAux target true xs
      else
        countValRunsAux target false xs

/-- `n` belongs to OEIS A338488: `n >= 1`, the maximum width of `SRS(n)` is `2`, width `2`
occurs on the main diagonal (`srsLegWidth n (srsRowLen n) = 2`), and width `2` occurs in
exactly one maximal contiguous run in `srsWidthsFull n`. -/
def InA338488 (n : ℕ) : Prop :=
  1 ≤ n ∧
  (∀ w ∈ srsWidthsFull n, w ≤ 2) ∧
  srsLegWidth n (srsRowLen n) = 2 ∧
  countValRunsAux 2 false (srsWidthsFull n) = 1

/-- OEIS A338488 conjecture: for every `k >= 1`, there exists an even positive integer `n`
in OEIS A338488 whose symmetric representation of `sigma(n)` has `2 * k - 1` parts (regions). -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, Even n ∧ InA338488 n ∧ srsNumParts n = 2 * k - 1 := by
  sorry

end OMA.S_oeis_a338488
