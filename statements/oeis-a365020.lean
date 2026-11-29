import Mathlib

/-!
# OEIS A365020: k^5 as a sum of seven positive fifth powers

Source: https://oeis.org/A365020
Credit: @Timochouk

A365020 lists, in increasing order, the positive integers `k` for which the Diophantine equation

  `k^5 = y_1^5 + y_2^5 + … + y_7^5`

has a solution in positive integers `y_1, …, y_7`, primitive or not:
`23, 26, 30, 34, 35, 38, 40, 41, 42, 46, 49, 51, 52, …`. The entry records the conjecture
(Chai Wah Wu, Aug 17 2023)

  the sequence contains all integers `≥ 78`, and `a(n) = n + 42` for `n ≥ 36`.

Both parts are stated in `main`.

Conventions. The `y_i` are positive integers, repetitions allowed, given as a function on
`Fin 7`. The sequence has offset `1`, so `a n` is `Nat.nth IsTerm (n - 1)`. These definitions
give the terms listed in the entry. A computer search over `k ≤ 85` finds exactly the listed
terms below `78`, finds every `k` from `78` to `85`, and gives `a(36) = 78`.

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_oeis_a365020

/-- `k ^ 5` is a sum of seven fifth powers of positive integers. -/
def IsTerm (k : ℕ) : Prop :=
  ∃ y : Fin 7 → ℕ, (∀ i, 0 < y i) ∧ k ^ 5 = ∑ i, y i ^ 5

/-- A365020(n), offset 1: the `n`-th such `k` in increasing order. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsTerm (n - 1)

/-- The conjecture of A365020: every integer `k ≥ 78` is a term, and `a(n) = n + 42` for
`n ≥ 36`. -/
theorem main : (∀ k : ℕ, 78 ≤ k → IsTerm k) ∧ (∀ n : ℕ, 36 ≤ n → a n = n + 42) := by
  sorry

end OMA.S_oeis_a365020
