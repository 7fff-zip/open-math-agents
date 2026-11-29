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

namespace OMA.S_oeis_a365265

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

/-- Membership predicate for OEIS A365265: `k = 2^(2*i+1) * s^2` (`i >= 0`, `s` odd), so
`sqrt(k/2) = 2^i * s` divides `k`, the symmetric representation of `sigma(k)` consists of a single
part (`(srsPartsList k).length = 1`, equivalently every width in `srsWidthsHalf k` is positive),
and its width at the diagonal equals `1` (`srsLegWidth k (srsRowLen k) = 1`). -/
def isA365265 (k : ℕ) : Prop :=
  (∃ i s : ℕ, Odd s ∧ k = 2 ^ (2 * i + 1) * s ^ 2) ∧
  (∀ t, 1 ≤ t → t ≤ srsRowLen k → 0 < srsLegWidth k t) ∧
  srsLegWidth k (srsRowLen k) = 1

/-- OEIS A365265 Conjecture (Hoft): for any `a = 2^(2*i+1) * s^2` (`s` odd) in A365265:
(1) for any odd prime divisor `p` of `s`, `a * p^2` is in A365265;
(2) for any odd prime `p` not dividing `s` with `sqrt(2*a) < p < 2*a`, `a * p^2` is in A365265. -/
theorem main :
    (∀ i s p : ℕ, Odd s → isA365265 (2 ^ (2 * i + 1) * s ^ 2) →
      Nat.Prime p → Odd p → p ∣ s →
      isA365265 (2 ^ (2 * i + 1) * s ^ 2 * p ^ 2)) ∧
    (∀ i s p : ℕ, Odd s → isA365265 (2 ^ (2 * i + 1) * s ^ 2) →
      Nat.Prime p → Odd p → ¬ p ∣ s →
      2 ^ (i + 1) * s < p → p < 2 * (2 ^ (2 * i + 1) * s ^ 2) →
      isA365265 (2 ^ (2 * i + 1) * s ^ 2 * p ^ 2)) := by
  sorry

end OMA.S_oeis_a365265
