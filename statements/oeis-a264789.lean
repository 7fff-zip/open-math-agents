import Mathlib

/-!
# OEIS A264789: the sqrt(3)*x+1 problem

Source: https://oeis.org/A264789
Credit: Sudharsan Rajendiran

A264789(n) is the number of steps needed to reach 1 or to enter the cycle in the sqrt(3)*x+1
problem: start with a number x; if x is even, divide it by 2, otherwise multiply it by sqrt(3),
add 1, and take the integer part. For n > 0 a trajectory either reaches 1, becomes periodic, or
diverges; the OEIS entry conjectures that a divergent trajectory cannot occur.
We state this conjecture: for every n ≥ 1, the trajectory of n is eventually periodic.

Conventions: `T x = if Even x then x / 2 else ⌊√3 * x + 1⌋₊`; eventually periodic means
`∃ i j, i < j ∧ T^[i] n = T^[j] n` (for a trajectory in ℕ this is the same as being bounded).
-/

namespace OMA.S_oeis_a264789

/-- One step of the sqrt(3)*x+1 problem. -/
noncomputable def T (x : ℕ) : ℕ := if Even x then x / 2 else ⌊Real.sqrt 3 * x + 1⌋₊

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ T^[i] n = T^[j] n := by
  sorry

end OMA.S_oeis_a264789
