import Mathlib

/-!
# A Golden–Thompson type inequality for moment generating functions?

Source: https://mathoverflow.net/questions/34351 (PV1707, 3 Aug 2010).
Credit: @yhay81

The Golden–Thompson inequality says `tr (exp (A + B)) ≤ tr (exp A * exp B)` for Hermitian
matrices `A`, `B`, with no commutativity hypothesis. For independent random variables
`E[exp (t (X₁ + X₂))] = E[exp (t X₁)] * E[exp (t X₂)]`. The question asks whether the analogous
inequality holds with no hypotheses on `X₁`, `X₂` (in particular without independence).

Stated here is the direct analogue: for any two real random variables on a probability space
whose relevant exponential moments are finite, and any real `t`,
`E[exp (t (X₁ + X₂))] ≤ E[exp (t X₁)] * E[exp (t X₂)]`.
-/

namespace OMA.S_mo_34351

open MeasureTheory

/-- The moment generating function of a sum of two arbitrary random variables is at most the
product of their moment generating functions. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X₁ X₂ : Ω → ℝ) (t : ℝ),
      Measurable X₁ → Measurable X₂ →
      Integrable (fun ω => Real.exp (t * X₁ ω)) μ →
      Integrable (fun ω => Real.exp (t * X₂ ω)) μ →
      Integrable (fun ω => Real.exp (t * (X₁ ω + X₂ ω))) μ →
      ∫ ω, Real.exp (t * (X₁ ω + X₂ ω)) ∂μ ≤
        (∫ ω, Real.exp (t * X₁ ω) ∂μ) * ∫ ω, Real.exp (t * X₂ ω) ∂μ := by
  sorry

end OMA.S_mo_34351
