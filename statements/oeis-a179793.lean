import Mathlib

/-!
# OEIS A179793: record minima of positive distances x^11 - y^2

Source: https://oeis.org/A179793
Credit: Sudharsan Rajendiran

A179793 lists records `d` of the positive distance `x^11 - y^2` (`x` a positive nonsquare integer,
`y` an integer), with the corresponding values of `x` in A179794. Artur Jasinski conjectured
(Jul 2010): for any `x ≥ A179794(n)`, the distance `x^11 - y^2` (with `x` not a square) cannot be
less than `A179793(n)`.

Conventions: we state the conjecture for each of the 22 listed pairs `(A179794(n), A179793(n))`
of the OEIS data, collected in `records`. Since `y^2 = (-y)^2`, `y` ranges over `ℕ`; positivity of
the distance is `y^2 < x^11`.
-/

namespace OMA.S_oeis_a179793

/-- The 22 listed pairs `(A179794(n), A179793(n))` from the OEIS data. -/
def records : List (ℕ × ℕ) :=
  [(2, 23),
   (3, 747),
   (6, 8847),
   (7, 12654),
   (8, 166831),
   (10, 484471),
   (14, 573055),
   (18, 1248668),
   (20, 1602775),
   (26, 8764352),
   (28, 72820023),
   (32, 94338007),
   (38, 143404871),
   (52, 155195023),
   (60, 262310000),
   (77, 1529935249),
   (145, 4884962400),
   (168, 19571071932),
   (222, 146228748359),
   (237, 318603821009),
   (268, 635586109888),
   (279, 1305633968055)]

/-- Conjecture: for each listed pair `(x₀, d)`, every nonsquare `x ≥ x₀` and every `y` with
`y^2 < x^11` satisfy `d ≤ x^11 - y^2`. -/
theorem main :
    ∀ p ∈ records, ∀ x y : ℕ, p.1 ≤ x → ¬ IsSquare x → y ^ 2 < x ^ 11 → p.2 ≤ x ^ 11 - y ^ 2 := by
  sorry

end OMA.S_oeis_a179793
