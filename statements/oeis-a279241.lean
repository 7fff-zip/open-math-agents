import Mathlib

/-!
# A279241: substitution in Euler's quadratic.

Source: https://oeis.org/A279241
Credit: @Aryan-Poonacha

The source uses integer inputs, including negative n in its displayed run.
-/

namespace OMA.S_oeis_a279241

theorem main : ∀ n m : ℤ, 2*n = m → 4*n^2 + 2*n + 41 = m^2 + m + 41 := by
  sorry

end OMA.S_oeis_a279241
