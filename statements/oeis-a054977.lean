import Mathlib

/-!
# OEIS A054977

`a(0) = 2` and `a(n) = 1` for `n ≥ 1`.

The sequence arises in the Gilbreath-Proth conjecture; see A036262.
-/

namespace OMA.S_oeis_a054977

/-- `a(0) = 2` and `a(n) = 1` for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 2 else 1

theorem main : ∀ n : ℕ, a n = if n = 0 then 2 else 1 := by
  sorry

end OMA.S_oeis_a054977
