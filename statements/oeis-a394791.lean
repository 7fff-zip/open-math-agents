import Mathlib

/-!
# OEIS A394791

Smallest positive integer `k` such that the symmetric representation of `sigma(k)`
(OEIS A237270 / A249351) has `2 * n` parts and two parts meet at the center of the Dyck path
(`n >= 1`).

Source: https://oeis.org/A394791

OEIS conjecture:
> Conjecture: a(n) is the smallest number k with 2*n 2-dense sublists of divisors of k
> and 2*A033676(k) + 1 = A033677(k).
-/

namespace OMA.S_oeis_a394791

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

/-- Two parts of `SRS(j)` meet at the center of the Dyck path: `j >= 2`, the central entry
(index `j - 1`) of `srsWidthsHalf j` is `0`, and the immediately preceding entry (index `j - 2`)
is strictly positive. -/
def srsMeetAtCenter (j : ℕ) : Prop :=
  2 ≤ j ∧ (srsWidthsHalf j).getD (j - 1) 0 = 0 ∧ 0 < (srsWidthsHalf j).getD (j - 2) 0

/-- OEIS A033676(`j`): largest divisor of `j` not exceeding `sqrt(j)`. -/
def a033676 (j : ℕ) : ℕ :=
  if h : (j.divisors.filter fun d => d * d ≤ j).Nonempty then
    (j.divisors.filter fun d => d * d ≤ j).max' h
  else 0

/-- OEIS A033677(`j`): smallest divisor of `j` at least `sqrt(j)`. -/
def a033677 (j : ℕ) : ℕ :=
  if h : (j.divisors.filter fun d => j ≤ d * d).Nonempty then
    (j.divisors.filter fun d => j ≤ d * d).min' h
  else 0

/-- OEIS A394791: smallest positive integer `k` whose symmetric representation of `sigma(k)`
has `2 * n` parts and two parts meet at the center of the Dyck path. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ srsNumParts k = 2 * n ∧ srsMeetAtCenter k}

/-- Smallest positive integer `k` with `2 * n` two-dense sublists of divisors and
`2 * A033676(k) + 1 = A033677(k)`. -/
noncomputable def a_dense (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ numTwoDenseSublists k = 2 * n ∧ 2 * a033676 k + 1 = a033677 k}

/-- OEIS A394791 conjecture: for every `n >= 1`, `a(n)` equals the smallest positive integer
`k` with `2 * n` two-dense sublists of divisors and `2 * A033676(k) + 1 = A033677(k)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = a_dense n := by
  sorry

end OMA.S_oeis_a394791
