import Mathlib

/-!
# The trajectory of 7 under the 5x+1 map (OEIS A185455)

Source: https://oeis.org/A185455
Credit: @jarrettbranch

A185455 is the trajectory of `7` under the map A185452: `n ↦ n/2` for even `n`,
`n ↦ (5n+1)/2` for odd `n`. It begins `7, 18, 9, 23, 58, 29, 73, 183, …`. The comments: *It is
conjectured that this trajectory is unbounded, but this is an open problem.*

Conventions:
* The trajectory is `f^[j] 7`, `j ≥ 0`. `main` states that it is unbounded.
-/

namespace OMA.S_oeis_a185455

/-- The map A185452. -/
def f (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

/-- The trajectory of `7` is unbounded. -/
theorem main : ∀ M : ℕ, ∃ j : ℕ, M < f^[j] 7 := by
  sorry

end OMA.S_oeis_a185455
