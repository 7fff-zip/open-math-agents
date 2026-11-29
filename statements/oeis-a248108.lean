import Mathlib

/-!
# OEIS A248108: areas of primitive Heronian triangles which are perfect squares

Source: https://oeis.org/A248108
Credit: Sudharsan Rajendiran

A248108 lists (without repetition) the areas `K` of primitive Heronian triangles that are perfect
squares: `36, 900, 7056, 32400, ...`. The entry conjectures that this sequence is infinite. We state
that the set of such areas is infinite.

Conventions: a primitive Heronian triangle has positive integer sides `a, b, c` satisfying the strict
triangle inequalities, `gcd(a, b, c) = 1`, and integer area `K > 0`; by Heron's formula the area is
`K` exactly when `16 K^2 = (a+b+c)(-a+b+c)(a-b+c)(a+b-c)` (computed in `ℤ`).
-/

namespace OMA.S_oeis_a248108

/-- `K` is the area of a primitive Heronian triangle. -/
def IsPrimHeronArea (K : ℕ) : Prop :=
  0 < K ∧ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧
    Nat.gcd (Nat.gcd a b) c = 1 ∧
    16 * (K : ℤ) ^ 2 = ((a : ℤ) + b + c) * (-(a : ℤ) + b + c) * ((a : ℤ) - b + c) * ((a : ℤ) + b - c)

theorem main : Set.Infinite {K : ℕ | IsPrimHeronArea K ∧ IsSquare K} := by
  sorry

end OMA.S_oeis_a248108
