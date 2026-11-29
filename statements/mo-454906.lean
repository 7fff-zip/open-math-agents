import Mathlib

/-!
# Measurability of two hitting times at the stopped σ-algebra

Source: https://mathoverflow.net/questions/454906

Let `B` be a Brownian motion with its complete natural filtration `𝓕`, let `a < 0 < b`, and
let `τ_a`, `τ_b` be the hitting times of `a` and `b`. The question asks whether the indicator
of `{τ_b < τ_a}` is measurable with respect to the stopped σ-algebra `𝓕_{τ_b}`. The answer
on the page says yes.

The answer does not use any property of Brownian motion beyond the fact that `τ_a` and `τ_b`
are stopping times. Formalized here is that general fact, which covers the question: for any
filtration `𝓕` indexed by the time set `[0, ∞)` and any two stopping times `σ` and `τ`
(possibly infinite), the event `{σ < τ}` is measurable with respect to `𝓕_σ`. Taking
`σ = τ_b` and `τ = τ_a` gives the question, since an indicator function is measurable exactly
when its set is.
-/

namespace OMA.S_mo_454906

open MeasureTheory

theorem main : ∀ (Ω : Type) [m : MeasurableSpace Ω] (𝓕 : Filtration NNReal m)
    (σ τ : Ω → WithTop NNReal) (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 τ →
    MeasurableSet[hσ.measurableSpace] {ω | σ ω < τ ω} := by
  sorry

end OMA.S_mo_454906
