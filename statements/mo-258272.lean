import Mathlib.Probability.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Comparison of tail behaviour of two bounded random variables given their moments

Source: https://mathoverflow.net/questions/258272 (Puzzled, 29 December 2016)

Credit: @yhay81

Two positive bounded random variables `X` and `Y` on a probability space have the same mean,
and `E (X ^ k) ≥ E (Y ^ k)` for every real `k > 1`. The question asks whether the distribution
functions then satisfy `F_X a ≤ F_Y a` for all `a` beyond some `a₀`.

This states the claim exactly as asked, with the boundedness hypothesis of the question
(each variable bounded above by a constant everywhere) and the distribution functions written
as `μ {ω | X ω ≤ a}`. The answer on MathOverflow shows that the comparison can fail infinitely
often once boundedness is dropped (all moments finite but unbounded support); that unbounded
variant is not stated here.
-/

namespace OMA.S_mo_258272

open MeasureTheory

theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ),
      Measurable X → Measurable Y → (∀ ω, 0 < X ω) → (∀ ω, 0 < Y ω) →
      (∃ C : ℝ, ∀ ω, X ω ≤ C) → (∃ C : ℝ, ∀ ω, Y ω ≤ C) →
      ∫ ω, X ω ∂μ = ∫ ω, Y ω ∂μ →
      (∀ k : ℝ, 1 < k → ∫ ω, Y ω ^ k ∂μ ≤ ∫ ω, X ω ^ k ∂μ) →
      ∃ a₀ : ℝ, ∀ a, a₀ < a → μ {ω | X ω ≤ a} ≤ μ {ω | Y ω ≤ a} := by
  sorry

end OMA.S_mo_258272
