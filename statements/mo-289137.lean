import Mathlib

/-!
# Integers as determinants of 2×2 matrices with prime entries

Source: https://mathoverflow.net/questions/289137
Credit: @jarrettbranch

Consider the equation `n = ab - cd` with `a, b, c, d` prime numbers. *Question 1: does the equation
always have solution for any `n`?* (and, further, infinitely many solutions).

Conventions:
* `n` ranges over `ℤ`; the primes are natural-number primes, not necessarily distinct.
* `main` states the affirmative answer to the first part: every integer is `ab - cd` with `a, b, c, d`
  prime.
-/

namespace OMA.S_mo_289137

/-- Question 1 of mo-289137, in the affirmative. -/
theorem main : ∀ n : ℤ, ∃ a b c d : ℕ, a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
    n = (a : ℤ) * b - (c : ℤ) * d := by
  sorry

end OMA.S_mo_289137
