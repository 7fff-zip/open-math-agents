import Mathlib

/-!
# A227777: least splitter of consecutive partial sums of `1/0! + 1/1! + ... = e`

Source: https://oeis.org/A227777
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

Suppose `x < y`. The least splitter of `x` and `y` is the least positive integer `d` such that
`x <= c/d < y` for some integer `c`. Let `s(n) = 1/0! + 1/1! + ... + 1/n!`. A227777(n)
(offset 1) is the least splitter of `s(n)` and `s(n+1)`:
1, 2, 3, 7, 39, 110, 252, 465, 1001, 9545, 27634, 136168, 589394, 398959, ...
(the splitting rationals 2, 5/2, 8/3, 19/7, 106/39, ... approach `e`).

Conjecture (Jon E. Schoenfield, Jun 28 2015): `a(n) <= n*sqrt(n!)` for all `n > 0`.

Formalization notes:
* `s n` is a rational number and `a n` is the least element (`sInf`) of the set of admissible
  denominators; this reproduces the listed terms.
* The inequality is stated in the real numbers.
-/

namespace OMA.S_oeis_a227777

/-- The partial sum `s(n) = ∑_{k=0..n} 1/k!`. -/
def s (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), (1 : ℚ) / (k.factorial : ℚ)

/-- A227777(n): the least `d > 0` such that `s(n) ≤ c/d < s(n+1)` for some integer `c`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | 0 < d ∧ ∃ c : ℤ, s n ≤ (c : ℚ) / (d : ℚ) ∧ (c : ℚ) / (d : ℚ) < s (n + 1)}

/-- `a(n) ≤ n √(n!)` for all `n > 0`. -/
theorem main : ∀ n : ℕ, 0 < n → (a n : ℝ) ≤ (n : ℝ) * Real.sqrt (n.factorial : ℝ) := by
  sorry

end OMA.S_oeis_a227777
