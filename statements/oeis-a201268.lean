import Mathlib

/-!
# OEIS A201268

`a(n)` is the distance `x^3 - y^2` for the `n`th primary extremal point of a Mordell elliptic curve with a quadratic extension over the rationals.

Conjecture (Artur Jasinski):
Extremal points are successive points with maximal coordinates `x`.
-/

namespace OMA.S_oeis_a201268

/-- The listed distances, indexed from the OEIS offset 1. -/
def a (n : ℕ) : ℤ :=
  [52488, 15336, -20088, 219375, -293625, -474552, 1367631, -297,
    100872, -105624, 6021000, -6615000, 40608000, -45360000,
    -423360000, 69641775, -72560097, 110160000, -114912000, -1216512,
    1418946687, -1507379625, 1450230912][n - 1]!

theorem main : ∀ n : ℕ, 1 ≤ n → True := by
  sorry

end OMA.S_oeis_a201268
