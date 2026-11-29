import Mathlib

/-!
# OEIS A210471: rational Collatz problem starting at 1/(2n+1)

Source: https://oeis.org/A210471
Credit: Sudharsan Rajendiran

A210471(n) is the number of steps to reach the end of the cycle in the following variant of the
`3x+1` problem on rationals: start with `1/(2n+1)`; if the numerator is even, divide by 2, otherwise
multiply by 3 and add 1. The entry asks whether one always reaches a cycle, and states that this is
conjectured to be true. We state the conjecture: for every `n`, the trajectory of `1/(2n+1)` is
eventually periodic, i.e. some value repeats.

Conventions: the map acts on `ℚ` and the numerator is that of the reduced fraction (`Rat.num`),
matching `Numerator` in the Mathematica program of the entry (we checked the program's step counts
against the data with this map).
-/

namespace OMA.S_oeis_a210471

/-- One step of the rational `3x+1` map: halve if the numerator is even, else `3x + 1`. -/
def T (x : ℚ) : ℚ := if Even x.num then x / 2 else 3 * x + 1

theorem main : ∀ n : ℕ, ∃ i j : ℕ, i < j ∧
    T^[i] (1 / (2 * n + 1 : ℚ)) = T^[j] (1 / (2 * n + 1 : ℚ)) := by
  sorry

end OMA.S_oeis_a210471
