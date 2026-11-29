import Mathlib

/-!
# OEIS A224299: Collatz problem with rational negative numbers 1/(2n+1), n negative

Source: https://oeis.org/A224299
Credit: Sudharsan Rajendiran

A224299 counts the steps needed to reach the end of the cycle in the 3x+1 trajectory starting with
1/(2n+1) for n = -1, -2, -3, ...: if the numerator is even, divide by 2, otherwise multiply by 3 and
add 1. The OEIS entry asks whether one always reaches the end of a cycle, and states that it is
conjectured that the answer is yes. We state this conjecture: for every m ≥ 1, the trajectory of
-1/(2m-1) (that is, 1/(2n+1) with n = -m) is eventually periodic.

Conventions: numbers are rationals in lowest terms (`x.num` is the numerator; since denominators
stay odd, its parity does not depend on reduction). The map is
`T x = if Even x.num then x / 2 else 3 * x + 1`, and eventually periodic means
`∃ i j, i < j ∧ T^[i] x = T^[j] x`.
-/

namespace OMA.S_oeis_a224299

/-- The 3x+1 map on rationals, by parity of the numerator. -/
def T (x : ℚ) : ℚ := if Even x.num then x / 2 else 3 * x + 1

theorem main :
    ∀ m : ℕ, 1 ≤ m → ∃ i j : ℕ, i < j ∧
      T^[i] (-1 / (2 * (m : ℚ) - 1)) = T^[j] (-1 / (2 * (m : ℚ) - 1)) := by
  sorry

end OMA.S_oeis_a224299
