import Mathlib

/-!
# Sum of multi-index factorials

Source: https://mathoverflow.net/questions/351148

Question (MathOverflow 351148). Fix `d ∈ ℕ \ {0}`. For `j ∈ ℕ \ {0}` let
`[j] = {α ∈ ℕ^d : α_1 + ⋯ + α_d = j}` and, for `α ∈ [j]`, let `α! = ∏_{i=1}^d α_i!`.
What is a good bound for `∑_{α ∈ [j]} α!` in terms of `j`, when `d` is fixed and `j` is large?

`main` states the sharp asymptotic answer: for every fixed `d ≥ 1`,
`∑_{α ∈ [j]} α! ∼ d · j!` as `j → ∞`, i.e. the ratio `(∑_{α ∈ [j]} α!) / j!` tends to `d`.
(For `d = 1` the sum is exactly `j!`, consistent with the limit `1`.)

Translation choices:
* `ℕ^d` is `Fin d → ℕ` (with `0 ∈ ℕ`, as the question's `[j]` must allow zero coordinates for
  `d > j`); `[j]` is `Finset.Nat.antidiagonalTuple d j`, the finite set of such tuples with
  coordinate sum `j`.
* "`∼`" is stated as convergence of the real ratio `S d j / j!` to `d`.
-/

namespace OMA.S_mo_351148

open Filter Topology

/-- `S d j = ∑_{α ∈ ℕ^d, |α| = j} ∏_i α_i!`, the sum in the question. -/
def S (d j : ℕ) : ℕ :=
  ∑ α ∈ Finset.Nat.antidiagonalTuple d j, ∏ i, (α i).factorial

/-- Sharp asymptotic answering the question: for fixed `d ≥ 1`, `S d j ∼ d · j!` as `j → ∞`. -/
theorem main : ∀ d : ℕ, 1 ≤ d →
    Tendsto (fun j : ℕ => (S d j : ℝ) / (j.factorial : ℝ)) atTop (𝓝 (d : ℝ)) := by
  sorry

end OMA.S_mo_351148
