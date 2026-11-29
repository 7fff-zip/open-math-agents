import Mathlib

/-!
# A245769: a(n) = Sum_{k=0..n} C(n, k) * C(n + k, k) / (2k - 1)

Source: https://oeis.org/A245769

`a(n)` is an integer since `C(n, k) * C(n + k, k) = C(n + k, 2k) * C(2k, k)` and
`C(2k, k) / (2k - 1) = 2 * Catalan(k - 1)` for `k > 0`; the sequence (offset 0) starts
-1, 1, 7, 25, 87, 329, 1359, 6001, ...

Conjecture of Zhi-Wei Sun in A245769: the sequence `a(n+1)/a(n)` (`n = 3, 4, ...`) is strictly
increasing to the limit `3 + 2 * sqrt 2`, and the sequence `a(n+1)^(1/(n+1)) / a(n)^(1/n)`
(`n = 5, 6, ...`) is strictly decreasing to the limit 1.

Formalization notes:
* `a` is defined over the rationals by the displayed formula (for `k = 0` the term is `1/(-1)`),
  so no rounding convention for the division is involved.
* "strictly increasing to the limit `3 + 2 * sqrt 2`" is stated as: strictly increasing from the
  index `n = 3` on, and convergent to `3 + 2 * sqrt 2`; likewise for the second sequence from
  `n = 5` on with limit 1.
* The roots are real powers; `a(n) > 0` for `n ≥ 1`, so they are the usual positive roots.
-/

namespace OMA.S_oeis_a245769

open Filter Topology

/-- A245769(n) = `∑_{k=0}^{n} C(n, k) * C(n + k, k) / (2k - 1)`. -/
def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℚ) * ((n + k).choose k : ℚ) / (2 * (k : ℚ) - 1)

/-- The ratio `a(n+1)/a(n)`. -/
noncomputable def ratio (n : ℕ) : ℝ :=
  ((a (n + 1) : ℚ) : ℝ) / ((a n : ℚ) : ℝ)

/-- The quotient of consecutive roots `a(n+1)^(1/(n+1)) / a(n)^(1/n)`. -/
noncomputable def rootRatio (n : ℕ) : ℝ :=
  ((a (n + 1) : ℚ) : ℝ) ^ ((1 : ℝ) / ((n : ℝ) + 1)) / ((a n : ℚ) : ℝ) ^ ((1 : ℝ) / (n : ℝ))

/-- Sun's conjecture on A245769. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → ratio n < ratio (n + 1)) ∧
      Tendsto ratio atTop (𝓝 (3 + 2 * Real.sqrt 2)) ∧
      (∀ n : ℕ, 5 ≤ n → rootRatio (n + 1) < rootRatio n) ∧
      Tendsto rootRatio atTop (𝓝 1) := by
  sorry

end OMA.S_oeis_a245769
