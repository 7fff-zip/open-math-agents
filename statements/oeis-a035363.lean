import Mathlib

/-!
# A035363

The partition numbers into even parts satisfy the empirical exponential sum
recorded in OEIS A035363.
-/

namespace OMA.S_oeis_a035363

/-- The number of partitions of `n` into even parts. -/
noncomputable def a (n : ℕ) : ℕ :=
  if Even n then Fintype.card (Nat.Partition (n / 2)) else 0

/--
`sum_{n >= 0} a(n) / exp(n * pi)` has the closed value
`exp(-pi/12) * sqrt(2) * Gamma(3/4) / pi^(1/4)`.
-/
theorem main :
    ∑' n : ℕ, (a n : ℝ) / Real.exp ((n : ℝ) * Real.pi) =
      Real.exp (-Real.pi / 12) * Real.sqrt 2 *
        Real.Gamma (3 / 4) / Real.pi ^ (1 / 4 : ℝ) := by
  sorry

end OMA.S_oeis_a035363
