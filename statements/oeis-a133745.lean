import Mathlib

/-!
# OEIS A133745: numbers n such that A062295(n) = A133743(n)

Source: https://oeis.org/A133745
Credit: Sudharsan Rajendiran

A133745 lists the `n` with `A133744(n) = 0`, where `A133744(n) = A062295(n) - A133743(n)`.
A062295 is the greedy sequence of squares (offset 1) in which all pairwise sums of not necessarily
distinct elements are distinct (a B_2 sequence), and A133743 is the greedy sequence of positive
squares in which all pairwise sums of distinct elements are distinct. The entry conjectures that
A133745 is infinite. We state: the set of `n >= 1` with `A062295(n) = A133743(n)` is infinite.

Conventions: each greedy sequence is built as a list, appending at each step the least positive
square larger than all previous terms that keeps the sum condition (requiring it to be larger is
equivalent to the greedy rule, since the condition only gets harder as the list grows). The sum
conditions are stated on list indices: for indices `i <= j`, `k <= l` (resp. `i < j`, `k < l`),
equal sums force `i = k` and `j = l`. Terms are read with offset 1.
-/

namespace OMA.S_oeis_a133745

/-- Pairwise sums of not necessarily distinct elements are distinct. -/
def SumsDistinct (L : List ℕ) : Prop :=
  ∀ i j k l : Fin L.length, i ≤ j → k ≤ l → L.get i + L.get j = L.get k + L.get l →
    i = k ∧ j = l

/-- Pairwise sums of distinct elements are distinct. -/
def SumsDistinctStrict (L : List ℕ) : Prop :=
  ∀ i j k l : Fin L.length, i < j → k < l → L.get i + L.get j = L.get k + L.get l →
    i = k ∧ j = l

/-- The first `n` terms of the greedy square sequence for the sum condition `P`. -/
noncomputable def greedy (P : List ℕ → Prop) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let L := greedy P n
    L ++ [sInf {s : ℕ | (∃ k : ℕ, 1 ≤ k ∧ s = k ^ 2) ∧ (∀ x ∈ L, x < s) ∧ P (L ++ [s])}]

/-- A062295(n), offset 1. -/
noncomputable def A062295 (n : ℕ) : ℕ := (greedy SumsDistinct n).getD (n - 1) 0

/-- A133743(n), offset 1. -/
noncomputable def A133743 (n : ℕ) : ℕ := (greedy SumsDistinctStrict n).getD (n - 1) 0

theorem main : Set.Infinite {n : ℕ | 1 ≤ n ∧ A062295 n = A133743 n} := by
  sorry

end OMA.S_oeis_a133745
