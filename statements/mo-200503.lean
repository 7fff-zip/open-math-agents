import Mathlib

/-!
# A fixed-time tail bound for weighted moving averages

Source: https://mathoverflow.net/questions/200503
Credit: @marcusbuffett

The bias term allows arbitrary real weights and vanishes when they sum to one. The concentration bound holds at every time with the same constants.
-/

namespace OMA.S_mo_200503

open MeasureTheory ProbabilityTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : ℤ → Ω → ℝ) (l u : ℝ), iIndepFun X μ →
      (∀ j, IdentDistrib (X j) (X 0) μ μ) →
      (∀ j, ∀ᵐ ω ∂μ, X j ω ∈ Set.Icc l u) →
      ∀ (p : ℕ) (a : Fin p → ℝ) (t : ℤ) (ε : ℝ), 0 ≤ ε →
      let m := ∫ ω, X 0 ω ∂μ
      let Y := fun ω => ∑ i, a i * X (t - (i.val : ℤ) - 1) ω
      μ.real {ω | ε + |((∑ i, a i) - 1) * m| ≤ |Y ω - m|} ≤
        2 * Real.exp (-2 * ε^2 / ((u-l)^2 * ∑ i, (a i)^2)) := by sorry

end OMA.S_mo_200503
