import Mathlib

/-!
# OEIS A399382: Least positive k such that k*n + 1 is squarefree

Source: https://oeis.org/A399382
Credit: Sudharsan Rajendiran

A399382(n) is the minimum positive integer `k` such that `k*n + 1` is squarefree, and A399381(n)
is the minimum positive integer `k` such that `k*n - 1` is squarefree. Aidan Markey (Sep 13 2026)
conjectures that the averages of the first `n` terms of A399382 and the first `n` terms of A399381
tend to the same constant as `n` grows. We state: there is a real `c` such that both averages
`(1/n) * Sum_{m=1..n} A399382(m)` and `(1/n) * Sum_{m=1..n} A399381(m)` tend to `c`.

Conventions: offset 1 for both sequences; the minimum is `sInf` of the (nonempty) set of valid `k`.
For `k, n ≥ 1`, `k*n - 1` is a natural number (no truncation occurs).
-/

namespace OMA.S_oeis_a399382

/-- A399382(n): the least positive `k` with `k*n + 1` squarefree. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | 0 < k ∧ Squarefree (k * n + 1)}

/-- A399381(n): the least positive `k` with `k*n - 1` squarefree. -/
noncomputable def b (n : ℕ) : ℕ := sInf {k | 0 < k ∧ Squarefree (k * n - 1)}

theorem main : ∃ c : ℝ,
    Filter.Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, (a m : ℝ)) / n) Filter.atTop (nhds c) ∧
    Filter.Tendsto (fun n : ℕ => (∑ m ∈ Finset.Icc 1 n, (b m : ℝ)) / n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a399382
