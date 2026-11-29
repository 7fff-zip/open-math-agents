import Mathlib

/-!
# OEIS A360378: Wythoff-array columns of the primes

Source: https://oeis.org/A360378
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of the column of the Wythoff array (A035513) that includes `prime(n)`
(`2, 3, 4, 2, 3, 6, 1, 1, 2, 5, …`). Conjecture: every positive integer occurs infinitely many
times in this sequence.

Conventions:
* The Wythoff array (A035513) has rows and columns indexed from `1`:
  `W(r,1) = ⌊⌊r φ⌋ φ⌋`, `W(r,2) = ⌊⌊r φ⌋ φ²⌋` and `W(r,k) = W(r,k-1) + W(r,k-2)` for `k ≥ 3`,
  where `φ` is the golden ratio. (Row 1 is `1, 2, 3, 5, 8, …`, row 2 is `4, 7, 11, 18, …`.) Every
  positive integer occurs in it exactly once, so "the column that includes `m`" is well defined;
  `wythoff r 0` is a junk value and column `0` is never used.
* `prime(n)` is `Nat.nth Nat.Prime (n - 1)` for `n ≥ 1`.
* "`c` occurs infinitely many times" means: there are infinitely many `n ≥ 1` such that
  `prime(n)` lies in column `c`, i.e. `prime(n) = W(r,c)` for some row `r ≥ 1`.
-/

namespace OMA.S_oeis_a360378

open Real

/-- The Wythoff array `W(r,k)` (A035513), `r, k ≥ 1`. -/
noncomputable def wythoff (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => ⌊(⌊(r : ℝ) * goldenRatio⌋₊ : ℝ) * goldenRatio⌋₊
  | 2 => ⌊(⌊(r : ℝ) * goldenRatio⌋₊ : ℝ) * goldenRatio ^ 2⌋₊
  | k + 3 => wythoff r (k + 2) + wythoff r (k + 1)

/-- Every column number `c ≥ 1` is the Wythoff column of infinitely many primes. -/
theorem main : ∀ c : ℕ, 1 ≤ c →
    {n : ℕ | 1 ≤ n ∧ ∃ r : ℕ, 1 ≤ r ∧ wythoff r c = Nat.nth Nat.Prime (n - 1)}.Infinite := by
  sorry

end OMA.S_oeis_a360378
