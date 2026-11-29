import Mathlib

/-!
# There is no perfect triangle

Source: arXiv:2107.03197
Credit: @jarrettbranch

A Heron triangle (after rescaling) has rational sides and rational area. The paper recalls: *A
perfect triangle is a Heron triangle with all three medians being rational, and it is a longstanding
conjecture that no such triangle exists.*

Conventions:
* Sides `a, b, c` are positive rationals satisfying the strict triangle inequalities.
* By Heron's formula the area is rational iff `(a+b+c)(-a+b+c)(a-b+c)(a+b-c)` is the square of a
  rational. The median to side `a` is `√(2b^2 + 2c^2 - a^2)/2`, so it is rational iff
  `2b^2 + 2c^2 - a^2` is the square of a rational; similarly for the other two medians.
* `main` states the conjecture.
-/

namespace OMA.S_arxiv_2107_03197

/-- There is no perfect triangle. -/
theorem main : ¬ ∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧
    IsSquare ((a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c)) ∧
    IsSquare (2 * b ^ 2 + 2 * c ^ 2 - a ^ 2) ∧ IsSquare (2 * a ^ 2 + 2 * c ^ 2 - b ^ 2) ∧
    IsSquare (2 * a ^ 2 + 2 * b ^ 2 - c ^ 2) := by
  sorry

end OMA.S_arxiv_2107_03197
