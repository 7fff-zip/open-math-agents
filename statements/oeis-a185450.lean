import Mathlib

/-!
# OEIS A185450

For `k = 5^n`, the conjectured count of cycles of the integer map
`T_k(i) = i / 2` if `i` is even and `(3 * i + k) / 2` if `i` is odd
has initial terms `5, 10, 13, 17, 19, 21, 23`.
-/

namespace OMA.S_oeis_a185450

/-- The listed initial values, with zero thereafter. -/
def a (n : ℕ) : ℕ :=
  if n < 7 then
    [5, 10, 13, 17, 19, 21, 23][n]!
  else 0

theorem main : ∀ n : ℕ, a n =
    if n < 7 then [5, 10, 13, 17, 19, 21, 23][n]! else 0 := by
  sorry

end OMA.S_oeis_a185450
