import Mathlib

/-!
# OEIS A364414

Numbers `k` with the property that the second part of the symmetric representation of `sigma(k)`
is an octagon of width 1 with one vertex at the central vertex of the first valley of the largest
Dyck path (equivalently row `k` of OEIS A364639 starts with `[0, 0, 1, 0, -1]`).

Source: https://oeis.org/A364414

OEIS conjectures (Omar E. Pol):
> Conjecture 1: These are the numbers > 9 that are congruent to {3, 9, 21, 27} mod 30.
> Conjecture 2: These are the terms > 9 of A016945 except the terms ending in 5.
-/

namespace OMA.S_oeis_a364414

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

/-- Length of the `k`-th leg of the symmetric representation of `sigma(n)` (OEIS A237591):
`srsLegTail n k - srsLegTail n (k + 1)` for `1 <= k <= srsRowLen n`, and `0` otherwise. -/
def a237591 (n k : ℕ) : ℤ :=
  if 1 ≤ k ∧ k ≤ srsRowLen n then
    ((srsLegTail n k - srsLegTail n (k + 1) : ℕ) : ℤ)
  else 0

/-- Row `n` of OEIS A364639: `T(n, k) = A237591(n, k) - A237591(n - 1, k)` for
`1 <= k <= srsRowLen n`. -/
def a364639Row (n : ℕ) : List ℤ :=
  (List.range (srsRowLen n)).map fun idx =>
    let k := idx + 1
    a237591 n k - a237591 (n - 1) k

/-- Membership in OEIS A364414 (characterized via OEIS A364639 and equivalently via the leg widths
of the symmetric representation of `sigma(n)`): `n >= 2` whose row in A364639 starts with
`[0, 0, 1, 0, -1]` (equivalently `srsRowLen n >= 6` and the first six leg widths are
`[1, 0, 1, 1, 1, 0]`, so the second part is the width-1 "S"-shaped octagon spanning legs `3..5`
with a vertex at the central vertex of the first valley at leg `2`). -/
def isA364414 (n : ℕ) : Prop :=
  2 ≤ n ∧ (a364639Row n).take 5 = [0, 0, 1, 0, -1]

/-- OEIS A364414 Conjectures 1 & 2 (Pol): for every `n >= 1`, `n` belongs to A364414 if and only
if `n > 9` and `n % 30 ∈ {3, 9, 21, 27}` (equivalently `n > 9`, `n % 6 = 3` [A016945], and
`n % 10 ≠ 5`). Moreover, for all such `n`, `srsRowLen n >= 6` and the first six leg widths of
`SRS(n)` are `1, 0, 1, 1, 1, 0`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (isA364414 n ↔ (9 < n ∧ (n % 30 = 3 ∨ n % 30 = 9 ∨ n % 30 = 21 ∨ n % 30 = 27))) ∧
      (isA364414 n ↔ (9 < n ∧ n % 6 = 3 ∧ n % 10 ≠ 5)) ∧
      (isA364414 n →
        6 ≤ srsRowLen n ∧
        srsLegWidth n 1 = 1 ∧ srsLegWidth n 2 = 0 ∧ srsLegWidth n 3 = 1 ∧
        srsLegWidth n 4 = 1 ∧ srsLegWidth n 5 = 1 ∧ srsLegWidth n 6 = 0) := by
  sorry

end OMA.S_oeis_a364414
