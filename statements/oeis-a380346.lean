import Mathlib

/-!
# OEIS A380346

Number of corona for a hexagon of edge n with diamonds of side 1.

Conjecture:
`a(n) = n^6 + 6*n^5 + 21*n^4 + 44*n^3 + 60*n^2 + 48*n + 18`.
-/

namespace OMA.S_oeis_a380346

/-- `a(n) = n^6 + 6*n^5 + 21*n^4 + 44*n^3 + 60*n^2 + 48*n + 18`. -/
def a (n : ℕ) : ℕ :=
  n ^ 6 + 6 * n ^ 5 + 21 * n ^ 4 + 44 * n ^ 3 + 60 * n ^ 2 + 48 * n + 18

theorem main : ∀ n : ℕ,
    a n = n ^ 6 + 6 * n ^ 5 + 21 * n ^ 4 + 44 * n ^ 3 + 60 * n ^ 2 + 48 * n + 18 := by
  sorry

end OMA.S_oeis_a380346
