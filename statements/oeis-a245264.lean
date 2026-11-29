import Mathlib

/-!
# Growth ratio of generations in the tree of Gaussian rationals (A233696 / A245264)

Source: https://oeis.org/A245264
Credit: @max-otc

Claim: with g(1) = {0} and g(n) the new elements among x+1, i*x, 1/x (x ≠ 0) for x in g(n-1), excluding anything in an earlier generation, the limit of |g(n+1)|/|g(n)| exists and satisfies 2 < lim < 3.
Conventions: `gen k` is g(k+1) (so `gen 0 = {0}`); the ratio of consecutive terms is the same sequence shifted by one index, so the limit is unchanged. Elements live in ℂ.
Not stated here: nothing omitted.
-/

namespace OMA.S_oeis_a245264

/-- One step: the new generation (children not seen before) and the updated set of all seen elements. -/
def step (p : Set ℂ × Set ℂ) : Set ℂ × Set ℂ :=
  ({y | ∃ x ∈ p.1, y = x + 1 ∨ y = Complex.I * x ∨ (x ≠ 0 ∧ y = x⁻¹)} \ p.2,
   p.2 ∪ ({y | ∃ x ∈ p.1, y = x + 1 ∨ y = Complex.I * x ∨ (x ≠ 0 ∧ y = x⁻¹)} \ p.2))

/-- Pair (current generation, all elements seen so far). -/
def state : ℕ → Set ℂ × Set ℂ
  | 0 => ({0}, {0})
  | n + 1 => step (state n)

/-- `gen k` is the (k+1)-th generation g(k+1). -/
def gen (k : ℕ) : Set ℂ := (state k).1

theorem main : ∃ L : ℝ, Filter.Tendsto
    (fun n : ℕ => ((gen (n + 1)).ncard : ℝ) / ((gen n).ncard : ℝ)) Filter.atTop (nhds L)
    ∧ 2 < L ∧ L < 3 := by
  sorry

end OMA.S_oeis_a245264
