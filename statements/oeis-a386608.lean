import Mathlib

/-!
# OEIS A386608

`a(n)` is the smallest number `k` for which the smallest part of the symmetric
representation of `sigma(k)`, `SRS(k)` (OEIS A237270 / A249351), has size `n`
(or `0` if no such `k` exists).

Source: https://oeis.org/A386608

OEIS conjecture (Hartmut F. W. Hoft):
> Conjecture: For each `n >= 1`, `max( k : n = min(SRS(k)) ) <= n^2`, with equality
> holding for odd primes and their powers.
-/

namespace OMA.S_oeis_a386608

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

/-- Predicate stating that `n` is the smallest part of the symmetric representation of `sigma(k)`:
`n` occurs in `srsPartsList k` and every part in `srsPartsList k` is at least `n`. -/
def isMinSRSPart (k n : ℕ) : Prop :=
  (n : ℤ) ∈ srsPartsList k ∧ ∀ p ∈ srsPartsList k, (n : ℤ) ≤ p

/-- OEIS A386608 Conjecture (Hoft):
(1) For every `n >= 1` and `k >= 1`, if the smallest part of `SRS(k)` has size `n`, then `k <= n^2`
(i.e. `max { k : n = min(SRS(k)) } <= n^2`).
(2) Equality `k = n^2` holds for every odd prime power `n = p^a` (`p` odd prime, `a >= 1`). -/
theorem main :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → isMinSRSPart k n → k ≤ n ^ 2) ∧
    (∀ p a : ℕ, Nat.Prime p → Odd p → 1 ≤ a → isMinSRSPart ((p ^ a) ^ 2) (p ^ a)) := by
  sorry

end OMA.S_oeis_a386608
