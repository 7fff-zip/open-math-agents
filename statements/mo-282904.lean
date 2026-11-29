import Mathlib

/-!
# Sums of three cubes: if 3 divides one of a, b, c, d, it divides another

Source: https://mathoverflow.net/questions/282904
Credit: @t1c1

The question studies `a³ + b³ + c³ = d³` in positive integers. It lists speculations and asks:
*Does there exist a counter-example to my two most recent speculations?* The first of those two is:
*If 3 divides a, b, c or d, then 3 also divides another integer amongst a, b, c, d.* This file
states that speculation (the second one, about cubes of perfect numbers, is not stated here).

Conventions: `a, b, c, d` are natural numbers with `a, b, c` positive (then `d` is positive too);
*another integer amongst a, b, c, d* means one of the other three variables.
-/

namespace OMA.S_mo_282904

theorem main : ∀ a b c d : ℕ, 0 < a → 0 < b → 0 < c → a ^ 3 + b ^ 3 + c ^ 3 = d ^ 3 →
    (3 ∣ a → 3 ∣ b ∨ 3 ∣ c ∨ 3 ∣ d) ∧ (3 ∣ b → 3 ∣ a ∨ 3 ∣ c ∨ 3 ∣ d) ∧
    (3 ∣ c → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ d) ∧ (3 ∣ d → 3 ∣ a ∨ 3 ∣ b ∨ 3 ∣ c) := by
  sorry

end OMA.S_mo_282904
