import Mathlib

/-!
# Comparing upper tails of sums of independent bounded variables

Source: https://mathoverflow.net/questions/155757
Credit: @marcusbuffett

The constants are uniform over independent families with values in the unit interval. The two thresholds use the expectation of the same sum.
-/

namespace OMA.S_mo_155757

open MeasureTheory ProbabilityTheory

theorem main :
    ∃ L L' c : ℝ, 1 < L ∧ L < L' ∧ c < 1 ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (n : ℕ) (X : Fin n → Ω → ℝ), iIndepFun X μ →
        (∀ i, Measurable (X i)) → (∀ i ω, X i ω ∈ Set.Icc 0 1) →
        let S := fun ω => ∑ i, X i ω
        let u := ∫ ω, S ω ∂μ
        μ.real {ω | L' * u < S ω} ≤ c * μ.real {ω | L * u < S ω} := by sorry

end OMA.S_mo_155757
