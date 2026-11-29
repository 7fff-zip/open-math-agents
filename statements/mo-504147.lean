import Mathlib

/-!
# Cuteness of a number: is it unbounded?

Source: https://mathoverflow.net/questions/504147

Credit: @max-otc

The cuteness of n is the number of ways to write n = a * b with a, b > 1 and a, b sharing no decimal digit.
The question asks whether cuteness can be arbitrarily large; this file states that it can (the direction the question suggests).
Conventions: ways are counted as unordered pairs {a, b}, so a < b. Since a = b would share all its digits, this loses nothing, and the ordered count is exactly twice the unordered one, so unboundedness is the same either way.
Not stated here: the specific 'cutest numbers' values found by Freddy Barrera in the listed ranges.
-/

namespace OMA.S_mo_504147

/-- Cuteness of n: the number of divisors a with 1 < a < n / a such that
a and n / a have disjoint sets of decimal digits. -/
def cuteness (n : ℕ) : ℕ :=
  ((n.divisors).filter (fun a =>
    1 < a ∧ a < n / a ∧
    Disjoint (Nat.digits 10 a).toFinset (Nat.digits 10 (n / a)).toFinset)).card

theorem main : ∀ k : ℕ, ∃ n : ℕ, k ≤ cuteness n := by
  sorry

end OMA.S_mo_504147
