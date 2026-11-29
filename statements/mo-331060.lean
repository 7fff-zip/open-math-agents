import Mathlib

/-!
# Sets in which the product of any two elements minus one is a square

Source: https://mathoverflow.net/questions/331060
Credit: Sudharsan Rajendiran

IMO 1986 Problem 1 shows that `{2, 5, 13}` has the property that `xy - 1` is a perfect square for all
distinct `x, y` in it, and cannot be extended by any `d`. The question asks for the largest `n` such
that there is a set of `n` distinct positive integers `x_1, ..., x_n` with `x_i x_j - 1` a perfect
square for all `i ≠ j`. We state the expected answer `n = 3` (no such set of four elements exists).

Conventions: sets are `Finset ℕ` of positive integers; since `x, y ≥ 1`, the truncated subtraction
`x * y - 1` is the integer `xy - 1`.
-/

namespace OMA.S_mo_331060

/-- `s` is a set of positive integers with `xy - 1` a perfect square for all distinct `x, y ∈ s`. -/
def Good (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, 0 < x) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → IsSquare (x * y - 1)

theorem main :
    IsGreatest {n : ℕ | ∃ s : Finset ℕ, s.card = n ∧ Good s} 3 := by
  sorry

end OMA.S_mo_331060
