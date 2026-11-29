import Mathlib

/-!
# Every positive rational as `(a⁵ + b⁵)/(c⁵ + d⁵)`

Source: https://mathoverflow.net/questions/200605
Credit: @petepp2

Proposition(`n`): every positive rational `r` can be written as `r = (aⁿ + bⁿ)/(cⁿ + dⁿ)` with
positive integers `a, b, c, d`. The source shows that it holds for `n = 1` and `n = 3` (explicit
parametrization) and fails for every even `n` (e.g. `r = 7/3` for `n = 2`), and asks for which odd
`n ≥ 5` it holds.

We state the first open case, `n = 5`, in the positive form.
-/

namespace OMA.S_mo_200605

/-- MathOverflow 200605, case `n = 5`: every positive rational is `(a⁵ + b⁵)/(c⁵ + d⁵)` with
positive integers `a, b, c, d`. -/
theorem main : ∀ r : ℚ, 0 < r → ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    r = ((a : ℚ) ^ 5 + (b : ℚ) ^ 5) / ((c : ℚ) ^ 5 + (d : ℚ) ^ 5) := by
  sorry

end OMA.S_mo_200605
