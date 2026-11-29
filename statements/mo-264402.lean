import Mathlib

/-!
# MathOverflow 264402: solutions of a general Nesbitt-type diophantine equation

Source: https://mathoverflow.net/questions/264402
Credit: Sudharsan Rajendiran

For `m` positive integers `a_1, ..., a_m` consider
`a_1/(a_2+...+a_m) + a_2/(a_1+a_3+...+a_m) + ... + a_m/(a_1+...+a_{m-1}) = n`.
For `m = 3` positive integer solutions with integer `n` are known to exist. The question asks
whether solutions exist for every `m ≥ 4` (solutions were found for all `3 ≤ m ≤ 30`).
We state the affirmative answer to this first question.

Conventions: the variables are `a : Fin m → ℕ`, all positive; the `i`-th denominator is the sum of all
the other variables, written `(∑ j, a j) - a i` in `ℚ`; `n` is a natural number.
-/

namespace OMA.S_mo_264402

/-- The left-hand side `∑ i, a i / (∑_{j ≠ i} a j)`, computed in `ℚ`. -/
def lhs {m : ℕ} (a : Fin m → ℕ) : ℚ :=
  ∑ i, (a i : ℚ) / ((∑ j, (a j : ℚ)) - a i)

theorem main :
    ∀ m : ℕ, 4 ≤ m → ∃ a : Fin m → ℕ, (∀ i, 0 < a i) ∧ ∃ n : ℕ, lhs a = n := by
  sorry

end OMA.S_mo_264402
