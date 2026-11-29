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

namespace OMA.S_oeis_a384930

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

/-- Sums of maximal contiguous strictly-positive runs in a list of integers. -/
def posRunSumsAux (acc : ℤ) : List ℤ → List ℤ
  | [] => if 0 < acc then [acc] else []
  | x :: xs =>
      if 0 < x then
        posRunSumsAux (acc + x) xs
      else
        (if 0 < acc then [acc] else []) ++ posRunSumsAux 0 xs

/-- Row `n` of OEIS A237270: list of parts (sums of maximal positive runs of widths) of
the symmetric representation of `sigma(n)`. -/
def srsPartsList (n : ℕ) : List ℤ :=
  posRunSumsAux 0 (srsWidthsFull n)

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

/-- Row `n` of OEIS A384149: sums of the maximal 2-dense sublists of positive divisors of `n`. -/
def a384149Row (n : ℕ) : List ℕ :=
  (splitDense 2 (sortedDivisors n)).map List.sum

/-- Row `n` of OEIS A384930: sums of the maximal 2-dense sublists of positive divisors of `n`
in reverse order (i.e., `T(n, k)` is the sum of the `(m + 1 - k)`-th 2-dense sublist). -/
def a384930Row (n : ℕ) : List ℕ :=
  (a384149Row n).reverse

/-- OEIS A384930 conjecture: for every `n >= 1`, the `n`-th row `T(n, k)` of A384930 satisfies
`T(n, k) = 2 * A237270(n, k) - A384149(n, k)` for all `1 <= k <= m`, where `A237270(n, k)` is the
`k`-th part of the symmetric representation of `sigma(n)` and `A384149(n, k)` is the sum of the
`k`-th 2-dense sublist of divisors of `n`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a384930Row n).map (fun x : ℕ => (x : ℤ)) =
        List.zipWith (fun (p : ℤ) (a : ℕ) => 2 * p - (a : ℤ)) (srsPartsList n) (a384149Row n) := by
  sorry

end OMA.S_oeis_a384930
