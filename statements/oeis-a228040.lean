import Mathlib

/-!
# Irrationality of the sums of reciprocals of the rows of the Wythoff array

Source: https://oeis.org/A228040

Credit: @max-otc

Conjecture (A228040 comments): for every row n ≥ 1 of the Wythoff array, the sum of the reciprocals of the entries of that row is irrational. For row 1 this is known (c - 1, with c from A079586).
Conventions: rows are indexed from n = 1, columns from k = 0. Row n starts with ⌊⌊nφ⌋φ⌋ and ⌊⌊nφ⌋φ²⌋, then each entry is the sum of the previous two. The floor of mφ is computed exactly as (m + Nat.sqrt (5 m²)) / 2.
-/

namespace OMA.S_oeis_a228040

/-- `g m = ⌊m φ⌋` with φ the golden ratio, computed in ℕ. -/
def g (m : ℕ) : ℕ := (m + Nat.sqrt (5 * m * m)) / 2

/-- Entry `k` (from 0) of row `n ≥ 1` of the Wythoff array. -/
def w (n : ℕ) : ℕ → ℕ
  | 0 => g (g n)
  | 1 => g (g n) + g n
  | (k + 2) => w n k + w n (k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n → Irrational (∑' k : ℕ, (1 : ℝ) / (w n k : ℝ)) := by
  sorry

end OMA.S_oeis_a228040
