import Mathlib

/-!
# Sums of two squares for powers of 1 + c^2
Formalizes the explicit pair named in the question: for k = 1 + c^2 and odd
exponent n = 2m + 1, the integer k^n is a sum of two squares of the distinct
positive integers a = k^m and b = c * k^m (here c > 1 so that a < b). This is
only the explicit example given in the question, not the asked-for bounds on
the largest possible b among all representations.

Source: https://mathoverflow.net/questions/422749
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_422749

theorem main : ∀ c m : ℕ, 1 < c →
    0 < (1 + c ^ 2) ^ m ∧ (1 + c ^ 2) ^ m < c * (1 + c ^ 2) ^ m ∧
    (1 + c ^ 2) ^ (2 * m + 1) = ((1 + c ^ 2) ^ m) ^ 2 + (c * (1 + c ^ 2) ^ m) ^ 2 := by sorry

end OMA.S_mo_422749
