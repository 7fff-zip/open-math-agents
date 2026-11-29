import Mathlib

/-!
# OEIS A402170 (additive variant): rows of the greedy no-rectangle sum array

Source: https://oeis.org/A402170
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

A402170 is the square array with border `T(n,0) = T(0,k) = 1` in which, for `n, k ≥ 1`,
`T(n,k)` is the least positive integer with `T(i,j) * T(n,k) ≠ T(i,k) * T(n,j)` for all
`0 ≤ i < n`, `0 ≤ j < k`. The entry's Variants paragraph states: if sums are used in place of
products (`v + T(i,j) ≠ T(i,k) + T(n,j)`, with the same border and the least positive `v`), the
result is the array of Algorithm 1 in arXiv:2503.19696 with `1` added to every entry, and
Conjecture 6.3 of that paper states that every positive-index row of the array in Algorithm 1
is a permutation of the nonnegative integers. That conjecture is stated here.

Conventions:
* `S : ℕ → ℕ → ℕ` is the additive array: `S n 0 = S 0 k = 1`, and for `n, k ≥ 1`, `S n k` is
  the least `v ≥ 1` with `v + S i j ≠ S i k + S n j` for all `i < n`, `j < k`. Each entry depends
  only on entries with smaller `n + k`, and only finitely many values are excluded, so `S` is
  uniquely determined; it is specified relationally.
* The Algorithm 1 array is `S n k - 1` (all entries of `S` are `≥ 1`). Row `n` is
  `k ↦ S n k - 1` for `k = 0, 1, 2, …`, including its first entry `0`, and "permutation of the
  nonnegative integers" means this map `ℕ → ℕ` is a bijection.
* Sanity check: row 1 is `0, 1, 2, 3, …` and row 2 is `0, 2, 1, 5, 7, 3, 10, 4, 13, …`
  (A002251, which OEIS links to the same paper).
-/

namespace OMA.S_oeis_a402170

/-- `S` is the additive (sum) variant of the A402170 array. -/
def IsSumArray (S : ℕ → ℕ → ℕ) : Prop :=
  (∀ n : ℕ, S n 0 = 1) ∧ (∀ k : ℕ, S 0 k = 1) ∧
    ∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      IsLeast {v : ℕ | 1 ≤ v ∧ ∀ i < n, ∀ j < k, v + S i j ≠ S i k + S n j} (S n k)

/-- Conjecture 6.3 of arXiv:2503.19696 as quoted in A402170: every row with positive index of
the Algorithm 1 array `S n k - 1` is a permutation of the nonnegative integers. -/
theorem main : ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 1 ≤ n →
    Function.Bijective fun k : ℕ => S n k - 1 := by
  sorry

end OMA.S_oeis_a402170
