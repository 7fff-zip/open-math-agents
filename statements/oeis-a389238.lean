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

namespace OMA.S_oeis_a389238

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

/-- Run-length compression removing consecutive duplicates from a list of integers. -/
def runLengthCompress : List ℤ → List ℤ
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
      if x = y then runLengthCompress (y :: xs) else x :: runLengthCompress (y :: xs)

/-- The symmetric width pattern of `SRS(n)` (OEIS A342592): run-length compression of
`srsWidthsFull n`. -/
def srsWidthPattern (n : ℕ) : List ℤ :=
  runLengthCompress (srsWidthsFull n)

/-- OEIS A389238 conjecture: for every odd `k >= 1` whose symmetric representation of `sigma(k)`
has 3 parts with the center part minimal among all parts, the width pattern of `SRS(k)` is
`10101` or `1012101`, and `k` is in OEIS A087718 (`k = p * q` with primes `p <= q < 2 * p`). -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → Odd k →
      (srsPartsList k).length = 3 →
      (∀ x ∈ srsPartsList k, (srsPartsList k).getD 1 0 ≤ x) →
      (srsWidthPattern k = [1, 0, 1, 0, 1] ∨ srsWidthPattern k = [1, 0, 1, 2, 1, 0, 1]) ∧
        (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ q < 2 * p ∧ k = p * q) := by
  sorry

end OMA.S_oeis_a389238
