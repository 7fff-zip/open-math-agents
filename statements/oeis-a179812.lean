import Mathlib

/-!
# OEIS A179812: record minima of positive distances x^15 - y^2

Source: https://oeis.org/A179812
Credit: Sudharsan Rajendiran

A179812 lists records `d` of the positive distance `x^15 - y^2` (`x` a positive nonsquare integer,
`y` an integer), with the corresponding values of `x` in A179813. The OEIS entry
conjectures: for any `x ≥ A179813(n)`, the distance `x^15 - y^2` (with `x` not a square) cannot be
less than `A179812(n)`, i.e. the listed records are the minima of all positive distances for `x`
from A179813(n) on.

Conventions: we state the conjecture for each of the first 20 listed pairs `(A179813(n), A179812(n))`,
collected in `records`. Since `y^2 = (-y)^2`, `y` ranges over `ℕ`; positivity of the distance is
`y^2 < x^15`.
-/

namespace OMA.S_oeis_a179812

/-- The first 20 pairs `(A179813(n), A179812(n))` from the OEIS data. -/
def records : List (ℕ × ℕ) :=
  [(2, 7),
   (3, 7538),
   (5, 283261),
   (6, 494576),
   (7, 4235622),
   (8, 7135951),
   (10, 38053824),
   (11, 55905695),
   (17, 185380312),
   (18, 1208691743),
   (23, 3263221507),
   (24, 14034746735),
   (27, 14732727599),
   (35, 24211719874),
   (45, 68491624661),
   (55, 136264246246),
   (56, 5337970328375),
   (76, 6845918569200),
   (78, 15505738619231),
   (84, 30037885135088)]

/-- Conjecture: for each listed pair `(x₀, d)`, every nonsquare `x ≥ x₀` and every `y` with
`y^2 < x^15` satisfy `d ≤ x^15 - y^2`. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 15 → p.2 ≤ x ^ 15 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179812
