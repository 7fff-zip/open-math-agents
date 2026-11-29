import Mathlib

/-!
# OEIS A281007

Number of middle divisors of the `n`-th positive integer that has at least one middle divisor
(`n >= 1`), where a divisor `d | j` is a middle divisor if `sqrt(j / 2) <= d < sqrt(2 * j)`
(equivalently `j <= 2 * d^2` and `d^2 < 2 * j`).

Source: https://oeis.org/A281007

OEIS conjecture (Omar E. Pol):
> Conjecture 2: also number of central subparts in the symmetric representation of sigma
> of the numbers j that have the property that the number of parts in the symmetric
> representation of sigma(j) is odd.
-/

namespace OMA.S_oeis_a281007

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

/-- Width of `SRS(j)` on the main diagonal (the number of central subparts of `SRS(j)`). -/
def srsDiagWidth (j : ℕ) : ℤ :=
  srsLegWidth j (srsRowLen j)

/-- Number of middle divisors of `j` (`j <= 2 * d^2` and `d^2 < 2 * j`). -/
def numMiddleDivisors (j : ℕ) : ℕ :=
  (j.divisors.filter fun d => j ≤ 2 * d ^ 2 ∧ d ^ 2 < 2 * j).card

/-- OEIS A281007: number of middle divisors of the `n`-th positive integer (`n >= 1`)
that has at least one middle divisor. -/
noncomputable def a (n : ℕ) : ℕ :=
  numMiddleDivisors (Nat.nth (fun j => 1 ≤ j ∧ 0 < numMiddleDivisors j) (n - 1))

/-- Number of central subparts (diagonal width) of the `n`-th positive integer (`n >= 1`)
whose symmetric representation of `sigma` has an odd number of parts. -/
noncomputable def a_srs (n : ℕ) : ℤ :=
  srsDiagWidth (Nat.nth (fun j => 1 ≤ j ∧ srsNumParts j % 2 = 1) (n - 1))

/-- OEIS A281007 Conjecture 2: for every `n >= 1`, `a(n)` equals the number of central
subparts in the symmetric representation of `sigma` of the `n`-th positive integer whose
symmetric representation of `sigma` has an odd number of parts. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (a n : ℤ) = a_srs n := by
  sorry

end OMA.S_oeis_a281007
