import Mathlib

/-!
# Irrationality of the sums of reciprocals of the rows of the Wythoff array

Source: https://oeis.org/A228041

Credit: @max-otc

Claim: for every row n ≥ 1 of the Wythoff array (A035513), the sum of the reciprocals of the entries of the row is irrational.
Conventions: rows are indexed from n = 1 (row 1 = 1,2,3,5,8,...; row 2 = 4,7,11,18,...; row 3 = 6,10,16,26,...). Columns are indexed from k = 0.
The first two entries of row n are ⌊⌊nφ⌋φ⌋ and ⌊⌊nφ⌋φ²⌋, and each later entry is the sum of the previous two.
The sum is the real tsum of 1/W(n,k) over k.
-/

namespace OMA.S_oeis_a228041

/-- Entry of row `n` (n ≥ 1), column `k` (from 0) of the Wythoff array. -/
noncomputable def wy (n : ℕ) : ℕ → ℕ
  | 0 => ⌊(⌊(n : ℝ) * Real.goldenRatio⌋₊ : ℝ) * Real.goldenRatio⌋₊
  | 1 => ⌊(⌊(n : ℝ) * Real.goldenRatio⌋₊ : ℝ) * Real.goldenRatio ^ 2⌋₊
  | (k + 2) => wy n k + wy n (k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → Irrational (∑' k : ℕ, (1 : ℝ) / (wy n k : ℝ)) := by
  sorry

end OMA.S_oeis_a228041
