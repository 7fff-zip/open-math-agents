import Mathlib

namespace OMA.S_mo_230175

open MeasureTheory

/--
MathOverflow 230175: For every integer `n ≥ 2` and real `α ∈ (0, 1/2]`,
`∑_{j=2}^n (1 / (j^α (j-1)^α)) ∫_{j-1}^j dx / (x^{1-α} (n-x)^α) ≤ ∫_0^1 dx / (x^{1-α} (n-x)^α)`.
-/
theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (α : ℝ), 0 < α → α ≤ 1 / 2 →
    ∑ j ∈ Finset.Icc 2 n,
      (1 / (((j : ℝ) ^ α) * (((j : ℝ) - 1) ^ α))) *
        ∫ x in ((j : ℝ) - 1)..(j : ℝ), (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) ≤
      ∫ x in (0 : ℝ)..1, (1 / (x ^ (1 - α) * ((n : ℝ) - x) ^ α)) := by
  sorry

end OMA.S_mo_230175
