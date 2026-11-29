import Mathlib

/-!
# Smallest solution of 24x = -1 (mod p)

The question states that for primes p >= 5 the smallest x with 1 <= x <= p - 1
and 24x = -1 (mod p) is (p^2 - 1)/24 - p * floor(p/24). This file formalizes
exactly that stated special case (a = 24, b = -1): with natural-number
division and subtraction, `x := (p^2 - 1)/24 - p * (p/24)` satisfies
1 <= x <= p - 1, p divides 24x + 1, and no smaller y >= 1 has p dividing 24y + 1.
It does not address the general congruence a x = b (mod p).

Source: https://mathoverflow.net/questions/358583
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_358583

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p →
    let x := (p ^ 2 - 1) / 24 - p * (p / 24)
    1 ≤ x ∧ x ≤ p - 1 ∧ p ∣ 24 * x + 1 ∧ ∀ y : ℕ, 1 ≤ y → y < x → ¬ p ∣ 24 * y + 1 := by sorry

end OMA.S_mo_358583
