import Mathlib

/-!
# OEIS A109411: minimal groups of consecutive integers with semiprime sums

Source: https://oeis.org/A109411
Credit: Sudharsan Rajendiran

Partition the sequence of positive integers into minimal groups (of consecutive integers) so that
the sum of the terms in each group is a semiprime; A109411 gives the sizes of the groups
(3, 1, 4, 1, 1, 5, ...: {1,2,3}, {4}, {5,...,8}, ...). The entry asks whether the sequence is
finite, i.e. whether the greedy construction can get stuck at a group start a for which no b ≥ a
makes a + (a+1) + ... + b a semiprime; Max Alekseyev (Jul 2005) believes the answer is that it
never gets stuck. We state this belief: the sequence is infinite.

Conventions: `start k` is the first element of the k-th group (k = 0, 1, ...), `start 0 = 1`, and
the next group starts right after the least b ≥ start k with semiprime sum (via `sInf`). A
semiprime is a number with exactly two prime factors counted with multiplicity. The statement
says that at every group start such a b exists (so `sInf` is attained and the sequence never
terminates).
-/

namespace OMA.S_oeis_a109411

/-- m is a semiprime: exactly two prime factors counted with multiplicity. -/
def IsSemiprime (m : ℕ) : Prop := (Nat.primeFactorsList m).length = 2

/-- The first element of the k-th group of the greedy partition. -/
noncomputable def start : ℕ → ℕ
  | 0 => 1
  | k + 1 => sInf {b : ℕ | start k ≤ b ∧ IsSemiprime (∑ i ∈ Finset.Icc (start k) b, i)} + 1

/-- A109411(k+1): the size of the k-th group (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := start n - start (n - 1)

/-- Conjecture: the greedy partition never gets stuck, so A109411 is infinite. -/
theorem main : ∀ k : ℕ, ∃ b : ℕ, start k ≤ b ∧ IsSemiprime (∑ i ∈ Finset.Icc (start k) b, i) := by
  sorry

end OMA.S_oeis_a109411
