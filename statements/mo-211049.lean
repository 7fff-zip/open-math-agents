import Mathlib

namespace OMA.S_mo_211049

open MeasureTheory

/-- MathOverflow 211049, "Inequality about moments of a random variable and of its conditional
expectation" https://mathoverflow.net/questions/211049

Let `X` be a bounded random variable with `𝔼X = 0`, let `𝒢` be any σ-field and
`Y := 𝔼[X | 𝒢]`. The asker wants to prove that for every `k`
`∑_{i=1}^{⌊k/2⌋} (k-2i)[𝔼X^{2i} 𝔼Y^{2(k-i)} - 𝔼X^{2(k-i)} 𝔼Y^{2i}] /
  ((2i-1)(2i)(2k-2i-1)(2k-2i)) ≤ 0`.

We state this claim for real random variables on a probability space: `X` measurable and
bounded with zero mean, `𝒢 = m` any sub-σ-algebra, `Y` Mathlib's conditional expectation
`condExp m P X`, and `k` any natural number (`⌊k/2⌋ = k / 2`). -/
theorem main : ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ), Measurable X → (∃ C : ℝ, ∀ ω, |X ω| ≤ C) → ∫ ω, X ω ∂P = 0 →
    ∀ (m : MeasurableSpace Ω), m ≤ mΩ → ∀ k : ℕ,
      ∑ i ∈ Finset.Icc 1 (k / 2),
        ((k : ℝ) - 2 * i) *
          ((∫ ω, X ω ^ (2 * i) ∂P) * (∫ ω, (condExp m P X ω) ^ (2 * (k - i)) ∂P) -
            (∫ ω, X ω ^ (2 * (k - i)) ∂P) * (∫ ω, (condExp m P X ω) ^ (2 * i) ∂P)) /
          ((2 * (i : ℝ) - 1) * (2 * i) * (2 * (k : ℝ) - 2 * i - 1) * (2 * k - 2 * i)) ≤ 0 := by
  sorry

end OMA.S_mo_211049
