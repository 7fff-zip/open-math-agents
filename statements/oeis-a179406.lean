import Mathlib

/-!
# OEIS A179406: conjectured records of positive distances x^5 - y^2

Source: https://oeis.org/A179406
Credit: Sudharsan Rajendiran

A179406 lists records `d` of the positive distance `x^5 - y^2` (`x` a positive nonsquare integer,
`y` an integer), with the corresponding values of `x` in A179407. The OEIS entry (Artur Jasinski)
conjectures: for any `x ≥ A179407(n)`, the distance `x^5 - y^2` (with `x` not a square) cannot be
less than `A179406(n)`, i.e. the listed records are the minima of all positive distances for `x`
from A179407(n) on. For a nonsquare `x` the least positive distance is attained at `y = ⌊√(x^5)⌋`.

Conventions: we state the conjecture for each of the first 26 listed pairs `(A179407(n), A179406(n))`,
collected in `records`. Since `y^2 = (-y)^2`, `y` ranges over `ℕ`; positivity of the distance is
`y^2 < x^5`.
-/

namespace OMA.S_oeis_a179406

/-- The first 26 pairs `(A179407(n), A179406(n))` from the OEIS data. -/
def records : List (ℕ × ℕ) :=
  [(8, 7),
   (55, 19),
   (76, 60),
   (377, 341),
   (430, 47776),
   (499, 70378),
   (655, 78846),
   (804, 115775),
   (1827, 220898),
   (5350, 780231),
   (10805, 2242100),
   (15433, 11889984),
   (22108, 26914479),
   (44729, 50406928),
   (44817, 77146256),
   (96001, 80117392),
   (747343, 284679759),
   (748635, 595974650),
   (952463, 2071791247),
   (7626590, 7825152599),
   (10741787, 67944824923),
   (17765262, 239370445391),
   (62689516, 599737104567),
   (79097418, 1631755643552),
   (172740906, 3979543124151),
   (201723052, 11189593811932)]

/-- Conjecture: for each listed pair `(x₀, d)`, every nonsquare `x ≥ x₀` and every `y` with
`y^2 < x^5` satisfy `d ≤ x^5 - y^2`. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 5 → p.2 ≤ x ^ 5 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179406
