import Mathlib

/-!
# A337455: numbers of the form `m + bigomega(m)`

Source: https://oeis.org/A337455
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A337455 (offset 1) lists the numbers of the form `m + bigomega(m)` with `m` a positive integer,
where `bigomega` counts prime factors with multiplicity:
1, 3, 4, 6, 8, 11, 12, 14, 15, 16, 17, 18, 20, 21, 23, ... For instance `12 = 10 + 2`.

Conjecture (Kucheriaviy, as reported by Charles R Greathouse IV, Dec 07 2022): `a(n) ≍ n`,
that is, these numbers have positive lower density. (Kucheriaviy proves
`a(n) << n log log n`.)

Formalization notes:
* `a n` for `n >= 1` is `Nat.nth` of the membership predicate at index `n - 1`.
* Since the terms are distinct positive integers, `a(n) >= n` always holds; `a(n) ≍ n` is
  therefore the upper bound `a(n) <= C * n` for some constant `C` and all `n >= 1`.
-/

namespace OMA.S_oeis_a337455

/-- `v` is of the form `m + Ω(m)` with `m > 0`. -/
def InSeq (v : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ v = m + ArithmeticFunction.cardFactors m

/-- A337455(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.nth InSeq (n - 1)

/-- `a(n) ≤ C n` for some constant `C` and all `n ≥ 1`. -/
theorem main : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (a n : ℝ) ≤ C * (n : ℝ) := by
  sorry

end OMA.S_oeis_a337455
