import Mathlib

/-!
# A332956: conjectures on symmetrical Zumkeller numbers

Source: https://oeis.org/A332956 (comments in the entry). Credit: @mjkang-estrella

A Zumkeller number is a positive integer whose divisors can be partitioned into two disjoint
sets with equal sum. A symmetrical Zumkeller number (A332956) is a number `s` whose divisors
can be partitioned into two disjoint sets with equal sum and whose non-divisors less than `s`
can also be partitioned in such a way. The entry states three conjectures:
1. Except for 6, the perfect numbers (A000396) are in the sequence.
2. At least one out of every twenty consecutive natural numbers is such a number.
3. At least one out of every four consecutive Zumkeller numbers is such a number.

`main` is the conjunction of the three.

Encoding. A partition of a finite set `S` into two disjoint sets with equal sum is a subset
`A ⊆ S` with `∑ A = ∑ (S \ A)`. The divisors of `n` are `Nat.divisors n`; Zumkeller numbers are
required to be positive (for `n = 0` the divisor finset is empty). The non-divisors of `s` less
than `s` are the `k` with `1 ≤ k < s` and `k ∤ s` (the entry's comment says "less than or equal
to n", which is the same set since `s ∣ s`). Perfect numbers are `Nat.Perfect`. In
Conjecture 2, "twenty consecutive natural numbers" are `m, m + 1, ..., m + 19`. In
Conjecture 3, the Zumkeller numbers in increasing order are `Nat.nth IsZumkeller i`
(`i = 0, 1, 2, ...`; there are infinitely many, e.g. every `6p` with `p` prime), and four
consecutive ones are those with indices `i, ..., i + 3`.
-/

namespace OMA.S_oeis_a332956

/-- `A ⊆ S` splits `S` into two disjoint sets with equal sum. -/
def IsEqualSumSplit (S A : Finset ℕ) : Prop :=
  A ⊆ S ∧ ∑ k ∈ A, k = ∑ k ∈ S \ A, k

/-- Zumkeller numbers (A083207): positive integers whose divisors can be partitioned into two
disjoint sets with equal sum. -/
def IsZumkeller (n : ℕ) : Prop :=
  0 < n ∧ ∃ A, IsEqualSumSplit n.divisors A

/-- The non-divisors of `n` less than `n`: the `k` with `1 ≤ k < n` and `k ∤ n`. -/
def nonDivisors (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter (fun k => ¬ k ∣ n)

/-- Symmetrical Zumkeller numbers (A332956): the divisors can be partitioned into two disjoint
sets with equal sum, and so can the non-divisors less than the number. -/
def IsSymZumkeller (n : ℕ) : Prop :=
  IsZumkeller n ∧ ∃ B, IsEqualSumSplit (nonDivisors n) B

/-- Conjectures 1, 2 and 3 of OEIS A332956. -/
theorem main :
    (∀ n : ℕ, Nat.Perfect n → n ≠ 6 → IsSymZumkeller n) ∧
    (∀ m : ℕ, ∃ s, m ≤ s ∧ s < m + 20 ∧ IsSymZumkeller s) ∧
    (∀ i : ℕ, ∃ j < 4, IsSymZumkeller (Nat.nth IsZumkeller (i + j))) := by
  sorry

end OMA.S_oeis_a332956
