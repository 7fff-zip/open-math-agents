import Mathlib

/-!
# OEIS A246138: ratio monotonicity for partial sums of A246065 divided by n^2

Source: https://oeis.org/A246138
Credit: Sudharsan Rajendiran

A246138(n) = (Sum_{k=0..n-1} A246065(k)) / n^2 (offset 1), where
A246065(n) = Sum_{k=0..n} C(n,k)^2 C(2k,k) / (2k-1). Zhi-Wei Sun conjectures that the sequence
`a(n+1)/a(n)` (`n = 4, 5, ...`) is strictly increasing to the limit 9, and that the sequence
`a(n+1)^(1/(n+1)) / a(n)^(1/n)` (`n = 3, 4, ...`) is strictly decreasing to the limit 1. We state
both claims (monotonicity and limits), as a conjunction.

Conventions: everything is computed in `ℚ` (the term `k = 0` of A246065 is `1/(-1) = -1`) and cast
to `ℝ`; roots are real powers `x ^ (1 / n : ℝ)` (all terms involved, `a(n)` for `n ≥ 3`, are
positive).
-/

namespace OMA.S_oeis_a246138

/-- A246065(n) = Sum_{k=0..n} C(n,k)^2 C(2k,k) / (2k-1), in `ℚ`. -/
def u (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) / (2 * (k : ℚ) - 1))

/-- A246138(n) = (Sum_{k=0..n-1} A246065(k)) / n^2, as a real number. -/
noncomputable def a (n : ℕ) : ℝ := ((∑ k ∈ Finset.range n, u k) / (n : ℚ) ^ 2 : ℚ)

open Filter Topology in
/-- Conjecture of A246138. -/
theorem main :
    StrictMonoOn (fun n : ℕ => a (n + 1) / a n) {n | 4 ≤ n} ∧
      Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 9) ∧
      StrictAntiOn (fun n : ℕ => a (n + 1) ^ (1 / ((n : ℝ) + 1)) / a n ^ (1 / (n : ℝ)))
        {n | 3 ≤ n} ∧
      Tendsto (fun n : ℕ => a (n + 1) ^ (1 / ((n : ℝ) + 1)) / a n ^ (1 / (n : ℝ))) atTop
        (𝓝 1) := by
  sorry

end OMA.S_oeis_a246138
