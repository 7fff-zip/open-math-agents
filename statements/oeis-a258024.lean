import Mathlib

/-!
# OEIS A258024: iterating floor(tan(x)) on natural numbers

Source: https://oeis.org/A258024
Credit: Sudharsan Rajendiran

A258024 lists the natural numbers `n` whose trajectory under `x ↦ floor(tan(x))` (`x` in radians)
eventually reaches the fixed point 1. The entry states the conjecture that, iterating `floor(tan)`
sufficiently often on `floor(tan(n))`, `n = 0..N`, gives a sequence of only 0's and 1's, for every
`N`. Equivalently: the trajectory of every natural number eventually reaches 0 or 1 (both are fixed
points, as `floor(tan 0) = 0` and `floor(tan 1) = 1`). This is the statement below.

Conventions: the map is `g : ℤ → ℤ`, `g x = ⌊tan x⌋` with `Real.tan`; trajectories pass through
negative integers (e.g. `3, -1, -2, 2, -3, 0`).
-/

namespace OMA.S_oeis_a258024

/-- The map `x ↦ floor(tan(x))` on the integers (`x` in radians). -/
noncomputable def g (x : ℤ) : ℤ := ⌊Real.tan x⌋

theorem main : ∀ n : ℕ, ∃ k : ℕ, g^[k] (n : ℤ) = 0 ∨ g^[k] (n : ℤ) = 1 := by
  sorry

end OMA.S_oeis_a258024
