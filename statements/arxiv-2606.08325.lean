import Mathlib

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace OMA.S_arxiv_2606_08325

local instance : MeasurableSpace Bool := ⊤

noncomputable def binaryValue {Ω : Type} (ξ : ℕ → Ω → Bool) (ω : Ω) : ℝ :=
  ∑' j : ℕ, (if ξ j ω then 1 else 0) / (2 : ℝ) ^ (j + 1)

noncomputable def weylMean (b : ℕ) (h : ℤ) (x : ℝ) (N : ℕ) : ℂ :=
  (∑ j ∈ Finset.range N,
    Complex.exp (((2 * Real.pi * (h : ℝ) * (b : ℝ) ^ j * x : ℝ) : ℂ) * Complex.I)) /
      (N : ℂ)

def AbsolutelyNormal (x : ℝ) : Prop :=
  ∀ (b : ℕ) (h : ℤ), 2 ≤ b → h ≠ 0 →
    Tendsto (weylMean b h x) atTop (𝓝 0)

/-- Theorem 1.1, a digit-variance sufficient condition for absolute normality. -/
theorem main :
    ∀ d : ℕ, 2 ≤ d → ∃ Γ : ℝ,
      ∀ (P : Polynomial ℝ), P.natDegree = d →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ξ : ℕ → Ω → Bool) (p : ℕ → ℝ),
        (∀ j, Measurable (ξ j)) → iIndepFun ξ μ →
        (∀ j, p j = (μ {ω | ξ j ω = true}).toReal) →
        (∀ᶠ j : ℕ in atTop,
          (Real.log ((j : ℝ) + 1)) ^ Γ *
            ((j : ℝ) + 1) ^ (-(((d : ℝ) - 1) / (d : ℝ))) ≤ p j * (1 - p j)) →
          ∀ᵐ ω ∂μ, AbsolutelyNormal (P.eval (binaryValue ξ ω)) := by
  sorry

end OMA.S_arxiv_2606_08325
