import Mathlib

/-!
# OEIS A103290

`a(n) = n * (n - 1) * (n^2 - n + 4) / 6`.

Conjecture: The sequence is given by this formula.
-/

namespace OMA.S_oeis_a103290

/-- `a(n) = n * (n - 1) * (n^2 - n + 4) / 6`. -/
def a (n : ℕ) : ℕ :=
  n * (n - 1) * (n ^ 2 - n + 4) / 6

theorem main : ∀ n : ℕ, a n = n * (n - 1) * (n ^ 2 - n + 4) / 6 := by
  sorry

end OMA.S_oeis_a103290
