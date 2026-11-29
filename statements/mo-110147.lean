import Mathlib

/-!
# Series for the envelope of triangle area bisectors

The question states that the ratio of the area of the deltoid (the envelope of the lines bisecting
the area of a triangle) to the area of the triangle is `3/4 * log 2 - 1/2`, and that this number
is also the sum of the series `∑_{n ≥ 1} 1 / ((4n - 1) (4n) (4n + 1))`.

This file formalizes the numerical identity between that series and `3/4 * log 2 - 1/2` (the
series converges to this value). It does not formalize the geometric deltoid statement or the
question of whether the series is connected to the deltoid.

Source: https://mathoverflow.net/questions/110147
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_110147

theorem main :
    HasSum (fun n : ℕ => 1 / ((4 * ((n : ℝ) + 1) - 1) * (4 * ((n : ℝ) + 1)) * (4 * ((n : ℝ) + 1) + 1)))
      (3 / 4 * Real.log 2 - 1 / 2) := by
  sorry

end OMA.S_mo_110147
