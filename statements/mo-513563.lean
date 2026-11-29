import Mathlib

/-!
# An inequality between weighted averages of logarithms

Source: https://mathoverflow.net/questions/513563
Credit: @jarrettbranch

The question asks to prove
`Σ_{k=1}^m k^x log k / Σ_{k=1}^m k^x - Σ_{k=1}^m (k-a)^x log(k-a) / Σ_{k=1}^m (k-a)^x ≥ log(a/m + 1)`
*for any m ∈ ℕ*, 1/2 ≤ a ≤ 1 and x ≥ 1/2* (supported by numerical tests).

Conventions:
* `m ≥ 1`; powers are real powers `Real.rpow`. For `a = 1` and `k = 1` the term `(k-a)^x log(k-a)`
  is `0^x · log 0 = 0` (with Mathlib's `Real.log 0 = 0`), which is also its limiting value.
* `main` states the inequality.
-/

namespace OMA.S_mo_513563

/-- The weighted average `Σ (k-a)^x log(k-a) / Σ (k-a)^x` over `k = 1, …, m`. -/
noncomputable def avg (m : ℕ) (a x : ℝ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - a) ^ x * Real.log ((k : ℝ) - a)) /
    ∑ k ∈ Finset.Icc 1 m, ((k : ℝ) - a) ^ x

/-- The inequality of mo-513563. -/
theorem main : ∀ (m : ℕ) (a x : ℝ), 1 ≤ m → 1 / 2 ≤ a → a ≤ 1 → 1 / 2 ≤ x →
    Real.log (a / m + 1) ≤ avg m 0 x - avg m a x := by
  sorry

end OMA.S_mo_513563
