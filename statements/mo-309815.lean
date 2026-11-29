import Mathlib

/-!
# The linear Diophantine quasivariety with a unique solution

The question considers the equation 6x + 3y + 2z = 13 in nonnegative integers x, y, z with the
constraints (x = 0 implies y = 0) and (x = 0 implies z = 0), and states that its solution set is
{(1,1,2)}. This formalizes exactly that stated example (not the general literature question):
the solutions are precisely the triple (1, 1, 2).

Source: https://mathoverflow.net/questions/309815
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_309815

theorem main : ∀ x y z : ℕ,
    (6 * x + 3 * y + 2 * z = 13 ∧ (x = 0 → y = 0) ∧ (x = 0 → z = 0)) ↔
      (x = 1 ∧ y = 1 ∧ z = 2) := by sorry

end OMA.S_mo_309815
