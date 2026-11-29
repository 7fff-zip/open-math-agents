import Mathlib

/-!
# A388425 conjecture: A368558 contains every positive even integer

Source: https://oeis.org/A388425

Credit: @max-otc

Claim: A368558(n) counts the fractions i/n (0 ≤ i ≤ n) lying in the Cantor set. The conjecture is that every positive even integer is a value of A368558, i.e. A388425 never takes the value 0.
Conventions: offset 1, n ≥ 1. All i with 0 ≤ i ≤ n are counted, not only reduced fractions, which matches the data (n=2 gives 2). Membership uses Mathlib's `cantorSet` in ℝ.
-/

namespace OMA.S_oeis_a388425

/-- A368558(n): the number of i with 0 ≤ i ≤ n such that i/n is in the Cantor set. -/
noncomputable def A368558 (n : ℕ) : ℕ :=
  {i : ℕ | i ≤ n ∧ ((i : ℝ) / (n : ℝ)) ∈ cantorSet}.ncard

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ A368558 n = 2 * m := by
  sorry

end OMA.S_oeis_a388425
