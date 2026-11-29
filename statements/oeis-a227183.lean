import Mathlib

/-!
# OEIS A227183: sum of parts of the partition encoded by the binary run lengths of n

Source: https://oeis.org/A227183
Credit: Sudharsan Rajendiran

A227183(n) is the sum of parts of the unique unordered partition encoded in the run lengths of the
binary expansion of `n`: reading the maximal runs of equal bits from the least significant end gives
run lengths `r_1, r_2, ..., r_k`; subtracting one from each run length after the first and taking
partial sums gives the parts `r_1 ≤ r_1 + r_2 - 1 ≤ ...` (e.g. `19 = 10011` gives runs `[2,2,1]`,
parts `[2,3,3]`, so `a(19) = 8`). The entry (Antti Karttunen) states that each `n` occurs
A000041(n) times in total, for the first time at A227368(n) and for the last time at position
A000225(n) = `2^n - 1`.

Conventions: offset `0`, `a(0) = 0` (empty expansion). Bits come from `Nat.bits` (least significant
first). A227368(n) is by definition the index where `n` first occurs, so that part is not an
additional claim and is omitted. We state, for every `n`: the set of `k` with `a(k) = n` has exactly
`p(n)` elements (`p(n)` = number of partitions of `n`, `Fintype.card (Nat.Partition n)`), and its
largest element is `2^n - 1`.
-/

namespace OMA.S_oeis_a227183

/-- Run lengths of a bit list, with the current bit `b` and current run length `c`. -/
def runsAux : List Bool → Bool → ℕ → List ℕ
  | [], _, c => [c]
  | x :: l, b, c => if x = b then runsAux l b (c + 1) else c :: runsAux l x 1

/-- Lengths of the maximal runs of equal bits in a list, in order. -/
def runs : List Bool → List ℕ
  | [] => []
  | x :: l => runsAux l x 1

/-- Parts after the first: each new part is the previous part plus the run length minus one. -/
def partsAux : ℕ → List ℕ → List ℕ
  | _, [] => []
  | p, r :: rs => (p + r - 1) :: partsAux (p + r - 1) rs

/-- The parts of the partition encoded by a list of run lengths. -/
def parts : List ℕ → List ℕ
  | [] => []
  | r :: rs => r :: partsAux r rs

/-- A227183(n): the sum of the parts of the partition encoded by the binary run lengths of `n`,
read from the least significant end. -/
def a (n : ℕ) : ℕ :=
  (parts (runs (Nat.bits n))).sum

theorem main :
    ∀ n : ℕ, Set.ncard {k : ℕ | a k = n} = Fintype.card (Nat.Partition n) ∧
      a (2 ^ n - 1) = n ∧ ∀ k : ℕ, a k = n → k ≤ 2 ^ n - 1 := by
  sorry

end OMA.S_oeis_a227183
