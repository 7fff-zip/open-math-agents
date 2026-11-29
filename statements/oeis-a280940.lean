import Mathlib

/-!
# OEIS A237270

Irregular triangle read by rows in which row `n` (`n >= 1`) lists the parts (areas of
maximal contiguous positive-width regions) of the symmetric representation of `sigma(n)`
(OEIS A237270 / A249351).

Source: https://oeis.org/A237270

OEIS conjectures (Omar E. Pol):
> Conjecture: T(n,k) is the average of the numbers of the k-th 2-dense sublist of divisors
> of n and of its conjugate.
> T(n, k) = (A384149(n, k) + A384149(n, m+1-k))/2, where m = A237271(n) is the row length.
-/

namespace OMA.S_oeis_a280940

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

/-- Counts of subparts (total positive width step-ups) in each maximal contiguous
strictly-positive run of a list of widths. -/
def posRunStepUpsAux (prev acc : ℤ) : List ℤ → List ℤ
  | [] => if 0 < acc then [acc] else []
  | x :: xs =>
      if 0 < x then
        posRunStepUpsAux x (acc + max 0 (x - prev)) xs
      else
        (if 0 < acc then [acc] else []) ++ posRunStepUpsAux 0 0 xs

/-- Row `n` of OEIS A280940: number of subparts in each part (maximal positive width run)
of the symmetric representation of `sigma(n)`. -/
def srsSubpartCounts (n : ℕ) : List ℤ :=
  posRunStepUpsAux 0 0 (srsWidthsFull n)

/-- Sorted list of positive divisors of `n`. -/
def sortedDivisors (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => 1 ≤ d ∧ d ∣ n

/-- Split a sorted list into maximal `B`-dense sublists (splitting whenever `B * last < d`). -/
def splitDenseAux (B : ℕ) (cur : List ℕ) (last : ℕ) : List ℕ → List (List ℕ)
  | [] => [cur.reverse]
  | d :: ds =>
      if B * last < d then
        cur.reverse :: splitDenseAux B [d] d ds
      else
        splitDenseAux B (d :: cur) d ds

/-- Maximal `B`-dense sublists of a sorted list. -/
def splitDense (B : ℕ) : List ℕ → List (List ℕ)
  | [] => []
  | d :: ds => splitDenseAux B [d] d ds

/-- Number of odd numbers in each maximal 2-dense sublist of positive divisors of `n`. -/
def oddCountsTwoDense (n : ℕ) : List ℤ :=
  (splitDense 2 (sortedDivisors n)).map (fun L => ((L.filter (fun d => d % 2 == 1)).length : ℤ))

/-- OEIS A280940 conjecture: for every `n >= 1`, the number of subparts in the `k`-th part of
the symmetric representation of `sigma(n)` equals the number of odd numbers in the `k`-th
2-dense sublist of positive divisors of `n`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → srsSubpartCounts n = oddCountsTwoDense n := by
  sorry

end OMA.S_oeis_a280940
