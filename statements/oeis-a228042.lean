import Mathlib

/-!
# Irrationality of the sums of reciprocals of the rows of the Wythoff array (A228042 conjecture)

Source: https://oeis.org/A228042

Credit: @max-otc

Claim: for every row n ≥ 1 of the Wythoff array, the sum of the reciprocals of its entries is irrational.
Conventions: rows are indexed from n = 1, and columns from k = 0 in Lean. Row n starts with
floor(floor(n φ) φ) and floor(floor(n φ) φ²), then each term is the sum of the previous two.
Row 1 is 1, 2, 3, 5, ... and row 2 is 4, 7, 11, ...
Not stated here: the comment's inequality h < 1 + s(n) floor(n τ) < c, and the limit s(n) → 0.
-/

namespace OMA.S_oeis_a228042

/-- Entry of row `n` of the Wythoff array, at column `k` counted from 0. -/
noncomputable def W (n : ℕ) : ℕ → ℕ
  | 0 => ⌊(⌊(n : ℝ) * Real.goldenRatio⌋₊ : ℝ) * Real.goldenRatio⌋₊
  | 1 => ⌊(⌊(n : ℝ) * Real.goldenRatio⌋₊ : ℝ) * Real.goldenRatio ^ 2⌋₊
  | (k + 2) => W n k + W n (k + 1)

/-- Every row of the Wythoff array has an irrational sum of reciprocals. -/
theorem main : ∀ n : ℕ, 1 ≤ n → Irrational (∑' k : ℕ, 1 / (W n k : ℝ)) := by
  sorry

end OMA.S_oeis_a228042
