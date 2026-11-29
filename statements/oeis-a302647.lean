import Mathlib

/-
# OEIS A302647

`a(n) = (2*n^2*(n^2 - 3) - (2*n^2 + 1)*(-1)^n + 1)/64`.

Conjecture: `a(n)` is the graph crossing number of the `(n+2)`-barbell graph,
assuming Guy's conjecture.
-/

namespace OMA.S_oeis_a302647

/-- OEIS formula, with offset 1. -/
def a (n : ℕ) : ℤ :=
  (2 * (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 3) -
    (2 * (n : ℤ) ^ 2 + 1) * (-1) ^ n + 1) / 64

theorem main : ∀ n : ℕ, a n =
    (2 * (n : ℤ) ^ 2 * ((n : ℤ) ^ 2 - 3) -
      (2 * (n : ℤ) ^ 2 + 1) * (-1) ^ n + 1) / 64 := by
  sorry

end OMA.S_oeis_a302647
