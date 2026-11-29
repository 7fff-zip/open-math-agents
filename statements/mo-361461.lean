import Mathlib

/-!
# Irrationality of ratios of products of logarithms of integers

Source: https://mathoverflow.net/questions/361461
Credit: Sudharsan Rajendiran

The question asks: let `a, b, c, d` be positive integers, none of which is a perfect power, with
`{a, b} ≠ {c, d}`. Is it true that `(log a · log b) / (log c · log d)` is irrational?
We state the affirmative answer.

Conventions: `n` is a perfect power if `n = m^k` for some natural numbers `m` and `k ≥ 2`; in
particular `1 = 1^2` is a perfect power, so all four numbers are at least `2` and all logarithms are
positive. The condition `{a, b} ≠ {c, d}` is the inequality of the finite sets `{a, b}` and `{c, d}`.
-/

namespace OMA.S_mo_361461

/-- `n` is a perfect power: `n = m^k` for some `m` and some `k ≥ 2`. -/
def IsPerfectPower (n : ℕ) : Prop :=
  ∃ m k : ℕ, 2 ≤ k ∧ m ^ k = n

theorem main :
    ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → 0 < d →
      ¬ IsPerfectPower a → ¬ IsPerfectPower b → ¬ IsPerfectPower c → ¬ IsPerfectPower d →
      ({a, b} : Finset ℕ) ≠ {c, d} →
      Irrational (Real.log a * Real.log b / (Real.log c * Real.log d)) := by
  sorry

end OMA.S_mo_361461
