import Mathlib

/-!
# The Collatz conjecture for powers of 3

Source: https://mathoverflow.net/questions/412276
Credit: @jarrettbranch

The question asks whether the `3n+1` conjecture is known for interesting unbounded classes of
numbers, in particular: *What about the case of numbers of form 3^x (simplest non-trivial
non-polynomial) where x ∈ ℤ. Do these satisfy Collatz conjecture?*

Conventions:
* `T(n) = n/2` for even `n`, `3n + 1` for odd `n`. The numbers are `3^x` with `x ∈ ℕ` (for
  negative `x`, `3^x` is not an integer).
* `main` states that every `3^x` reaches `1`. (The first question, about values of polynomials, is
  not formalized.)
-/

namespace OMA.S_mo_412276

/-- The Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The Collatz conjecture for the powers of `3`. -/
theorem main : ∀ x : ℕ, ∃ j : ℕ, T^[j] (3 ^ x) = 1 := by
  sorry

end OMA.S_mo_412276
