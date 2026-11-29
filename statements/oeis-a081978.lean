import Mathlib

/-!
# OEIS A081978: smallest triangular number with exactly n divisors

Source: https://oeis.org/A081978
Credit: Sudharsan Rajendiran

A081978(n) (offset 1) is the smallest triangular number with exactly `n` divisors, or `0` if no
such number exists. The comments record the conjecture that `a(2j) > 0` for all `j > 1` (checked
through `n = 2j = 1000`), i.e. that for every `j > 1` some triangular number has exactly `2j`
divisors. We state this existence claim directly.

Conventions: the triangular numbers are `T m = m (m + 1) / 2` for `m ≥ 1`; the number of divisors
of `t` is `(Nat.divisors t).card`.
-/

namespace OMA.S_oeis_a081978

/-- The `m`-th triangular number `m (m + 1) / 2`. -/
def tri (m : ℕ) : ℕ := m * (m + 1) / 2

/-- Conjecture: for every `j > 1` there is a (positive) triangular number with exactly `2j`
divisors, i.e. `A081978(2j) > 0`. -/
theorem main : ∀ j : ℕ, 1 < j → ∃ m : ℕ, 0 < m ∧ (Nat.divisors (tri m)).card = 2 * j := by
  sorry

end OMA.S_oeis_a081978
