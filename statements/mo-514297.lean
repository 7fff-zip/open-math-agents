import Mathlib.Data.Nat.Basic

/-!
# Positive solutions of a diagonal quartic equation

Bogdan Grechuk asks whether this equation has a solution with all four coordinates
positive. The example `(1, 0, 1, 0)` in the discussion explains the strict bounds.

[MathOverflow question 514297](https://mathoverflow.net/questions/514297)

Credit: @caprest
-/

namespace OMA.S_mo_514297

theorem main : ∃ x y z t : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < t ∧
    x ^ 4 + 3 * y ^ 4 = z ^ 4 + t ^ 4 := by
  sorry

end OMA.S_mo_514297
