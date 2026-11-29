import Mathlib

/-!
# Irrationality of the sums of reciprocals of the rows of the Wythoff array (A228043)

Source: https://oeis.org/A228043

Credit: @max-otc

Claim: for every row n ≥ 1 of the Wythoff array, the sum of the reciprocals of the entries of the row is irrational.
Conventions: row n (n ≥ 1) starts with floor(floor(n*phi)*phi) and floor(floor(n*phi)*phi^2), and every later term is the sum of the previous two (rows 1, 2, 3 are 1,2,3,5,...; 4,7,11,...; 6,10,16,...). The index k starts at 0 and column k+1 of the array is `wythoff n k`.
The OEIS text says c-1, the row 1 sum, is already known to be irrational. The conjecture covers the other rows, and the statement is made for all rows n ≥ 1.
-/

namespace OMA.S_oeis_a228043

/-- The golden ratio. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- First entry of row n of the Wythoff array. -/
noncomputable def first (n : ℕ) : ℕ := ⌊(⌊(n : ℝ) * phi⌋₊ : ℝ) * phi⌋₊

/-- Second entry of row n of the Wythoff array. -/
noncomputable def second (n : ℕ) : ℕ := ⌊(⌊(n : ℝ) * phi⌋₊ : ℝ) * phi ^ 2⌋₊

/-- Row n of the Wythoff array, indexed from 0, with the Fibonacci recurrence. -/
noncomputable def wythoff (n : ℕ) : ℕ → ℕ
  | 0 => first n
  | 1 => second n
  | (k + 2) => wythoff n k + wythoff n (k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → Irrational (∑' k : ℕ, (1 : ℝ) / (wythoff n k : ℝ)) := by
  sorry

end OMA.S_oeis_a228043
