import Mathlib

/-!
# Equidistribution of π·(2n+1)! modulo 1

Source: https://mathoverflow.net/questions/395069
Credit: @jarrettbranch

The question (title): *Conjecture: The sequence {π(2n+1)!} is equidistributed in the interval
(0,1)*, i.e. the fractional parts of `π (2n+1)!`, `n = 1, 2, …`, are uniformly distributed mod 1.

Conventions:
* Equidistribution is stated directly: for all `0 ≤ a ≤ b ≤ 1`, the proportion of `k ∈ [1, n]` with
  `{π (2k+1)!} ∈ [a, b)` tends to `b - a`.
-/

namespace OMA.S_mo_395069

open Filter Topology

/-- The number of `k ∈ [1, n]` with `{π (2k+1)!} ∈ [a, b)`. -/
noncomputable def count (a b : ℝ) (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k =>
    Int.fract (Real.pi * (Nat.factorial (2 * k + 1) : ℝ)) ∈ Set.Ico a b).card

/-- The conjecture of mo-395069. -/
theorem main : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun n : ℕ => (count a b n : ℝ) / n) atTop (𝓝 (b - a)) := by
  sorry

end OMA.S_mo_395069
