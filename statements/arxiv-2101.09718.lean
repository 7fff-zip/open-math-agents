import Mathlib

/-!
# The density of the set related to spoof odd perfect numbers

Source: arXiv:2101.09718
Credit: @jarrettbranch

The paper studies the set `S` of odd positive integers `n` with `2n/σ(n) - 1 = 1/x` for a positive
integer `x` (related to odd perfect and odd "spoof perfect" numbers), and conjectures *that the
amount of numbers in S below k is ∼ 10 log(k).*

Conventions:
* The equation is in `ℚ`; `σ = σ_1`. "Below `k`" counts `n ≤ k`; `log` is the natural logarithm.
* `main` states `#{n ≤ k : n ∈ S} / (10 log k) → 1` as `k → ∞`.
-/

namespace OMA.S_arxiv_2101_09718

open Filter Topology

/-- Membership in `S`. -/
def InS (n : ℕ) : Prop :=
  Odd n ∧ ∃ x : ℕ, 0 < x ∧ (2 * n : ℚ) / ArithmeticFunction.sigma 1 n - 1 = 1 / x

/-- The counting function of `S`. -/
noncomputable def count (k : ℕ) : ℕ := Nat.card {n : ℕ // n ≤ k ∧ InS n}

/-- The conjecture of arXiv:2101.09718. -/
theorem main : Tendsto (fun k : ℕ => (count k : ℝ) / (10 * Real.log k)) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2101_09718
