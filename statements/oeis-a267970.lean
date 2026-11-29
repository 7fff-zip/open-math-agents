import Mathlib

/-!
# OEIS A267970: numbers whose 5x+1 trajectory never repeats (conjectured list)

Source: https://oeis.org/A267970
Credit: Sudharsan Rajendiran

A267970 is the conjectured list of positive numbers `n` such that the Collatz-like map `T`
(`x -> 5x + 1` if `x > 1` is odd, `x -> x/2` if `x` is even), started at `n`, never repeats; these
are the numbers whose trajectory conjecturally diverges. The listed numbers have trajectories that
have not cycled in the first 10000 steps. We state the conjecture that the listed data terms
`7, 9, 11, 14, 18, 21, 22, 23, 25, 28, 29, 31, 35, 36, 37, 39, 41, 42, 44, 45, 46, 47, 49`
belong to the sequence, i.e. their trajectories never repeat.

Conventions: `T 1 = 1` (the map stops at 1, so reaching 1 counts as a repetition); the trajectory
`k ↦ T^[k] n` never repeats when it is injective.
-/

namespace OMA.S_oeis_a267970

/-- The map `T`: `x/2` for even `x`, `5x + 1` for odd `x > 1`, and `T 1 = 1`. -/
def T (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else if 1 < x then 5 * x + 1 else x

/-- Conjecture: the trajectories of the listed data terms never repeat. -/
theorem main : ∀ n ∈ ({7, 9, 11, 14, 18, 21, 22, 23, 25, 28, 29, 31, 35, 36, 37, 39, 41, 42, 44, 45,
    46, 47, 49} : Finset ℕ), Function.Injective (fun k : ℕ => T^[k] n) := by
  sorry

end OMA.S_oeis_a267970
