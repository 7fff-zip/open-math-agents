import Mathlib

/-!
# Sums of two squares that are prime: finite verification of observations 1 and 2
The question lists observations (unproved) about numbers `a^2 + b^2` being prime:
(1) every odd positive integer `n` can be written `n = a + b` with `a, b` positive
and `a^2 + b^2` prime; (2) for every positive integer `a` there is a positive `b`
with `a^2 + b^2` prime. This file formalizes a finite check of these two
observations: (1) for every odd `n` with `3 ≤ n < 100` (for `n = 1` no positive split
exists) and (2) for every `a` with `1 ≤ a ≤ 50`. Observation 3 and the full statements
are not formalized.

Source: https://mathoverflow.net/questions/342000

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_342000

theorem main :
    (∀ n : ℕ, 3 ≤ n → n < 100 → Odd n →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ (a ^ 2 + b ^ 2).Prime) ∧
    (∀ a : ℕ, 0 < a → a ≤ 50 → ∃ b : ℕ, 0 < b ∧ (a ^ 2 + b ^ 2).Prime) := by sorry

end OMA.S_mo_342000
