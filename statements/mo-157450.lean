import Mathlib

namespace OMA.S_mo_157450

/-- Bounded convolutions with binomial coefficients (MathOverflow question 157450).
The asker wants a family of positive, decaying functions `f_k` with
`f_k(d) ≥ f_k(d+1)` and `∑_{d=2}^{k} C(k,d) f_k(d) ≤ 1/k` for every `k ≥ 2`.
The statement asserts that such a family exists: each `f k` is positive,
nonincreasing, tends to `0`, and satisfies the binomial bound. -/
theorem main : ∃ f : ℕ → ℕ → ℝ,
    (∀ k d, 0 < f k d) ∧
    (∀ k d, f k (d + 1) ≤ f k d) ∧
    (∀ k, Filter.Tendsto (f k) Filter.atTop (nhds 0)) ∧
    ∀ k, 2 ≤ k → ∑ d ∈ Finset.Icc 2 k, (k.choose d : ℝ) * f k d ≤ 1 / k := by
  sorry

end OMA.S_mo_157450
