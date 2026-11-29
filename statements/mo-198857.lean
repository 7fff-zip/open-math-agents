import Mathlib

namespace OMA.S_mo_198857

/-- Expected number of missing coupon types under the product law of the draws. -/
noncomputable def expectedMissed {b : ℕ} (N : ℕ) (p : Fin b → ℝ) : ℝ :=
  ∑ x : Fin N → Fin b, (∏ j, p (x j)) *
    (∑ i : Fin b, if ∀ j, x j ≠ i then (1 : ℝ) else 0)

theorem main :
    ∀ (b N : ℕ), 0 < b → ∀ (p : Fin b → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    let u := (1 : ℝ) / b
    let tv := (∑ i, |p i - u|) / 2
    expectedMissed N p = (∑ i, (1 - p i) ^ N) ∧
      |expectedMissed N p - b * (1 - u) ^ N| ≤ 2 * N * tv := by
  sorry

end OMA.S_mo_198857
