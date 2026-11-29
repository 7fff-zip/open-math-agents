import Mathlib

/-!
# Perfect cuboids via sums of consecutive odd numbers

Source: https://mathoverflow.net/questions/141744
Credit: @jarrettbranch

The question rewrites the perfect cuboid problem (`a^2 + b^2 = x^2`, `a^2 + c^2 = y^2`,
`b^2 + c^2 = z^2`, `a^2 + b^2 + c^2 = R^2`) using `1 + 3 + ⋯ + (2R - 1) = R^2`, and asks whether
six squares (edges and face diagonals) can be simultaneously represented within a single sum of
consecutive odd numbers equal to the square of the space diagonal. Such a representation exists
exactly when a perfect cuboid exists.

Conventions:
* All seven unknowns are positive integers.
* `main` states the expected negative answer: no perfect cuboid exists.
-/

namespace OMA.S_mo_141744

/-- There is no perfect cuboid. -/
theorem main : ¬ ∃ a b c x y z R : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
    a ^ 2 + b ^ 2 = x ^ 2 ∧ a ^ 2 + c ^ 2 = y ^ 2 ∧ b ^ 2 + c ^ 2 = z ^ 2 ∧
    a ^ 2 + b ^ 2 + c ^ 2 = R ^ 2 := by
  sorry

end OMA.S_mo_141744
