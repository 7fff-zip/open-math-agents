import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_2609_30437

abbrev Frequency := ℤ × ℤ × ℝ
abbrev Spacetime := ℝ × ℝ × ℝ × ℝ

noncomputable def frequencyMeasure : Measure Frequency :=
  Measure.count.prod (Measure.count.prod volume)

noncomputable def spacetimeMeasure : Measure Spacetime :=
  let torus := (volume : Measure ℝ).restrict (Set.Ico 0 (2 * Real.pi))
  ((volume : Measure ℝ).restrict (Set.Icc 0 1)).prod (volume.prod (torus.prod torus))

def IsCutoff (χ : ℝ → ℝ) : Prop :=
  Function.Even χ ∧ ContDiff ℝ ⊤ χ ∧ (∀ x, χ x ∈ Set.Icc 0 1) ∧
    (∀ x, |x| ≤ 1 → χ x = 1) ∧ ∀ x, 2 < |x| → χ x = 0

/-- The unitary Fourier normalization and the mixed-sign quadratic phase. -/
noncomputable def evolve (χ : ℝ → ℝ) (N : ℕ) (f : Frequency → ℂ)
    (p : Spacetime) : ℂ :=
  let t := p.1
  let x := p.2.1
  let y₁ := p.2.2.1
  let y₂ := p.2.2.2
  let modes := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  let normFactor : ℝ := (2 * Real.pi * Real.sqrt (2 * Real.pi))⁻¹
  (normFactor : ℂ) * ∑ k₁ ∈ modes, ∑ k₂ ∈ modes, ∫ ξ : ℝ,
    let radius := Real.sqrt (ξ ^ 2 + (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)
    let phase := x * ξ + y₁ * k₁ + y₂ * k₂ -
      t * (ξ ^ 2 + (k₁ : ℝ) ^ 2 - (k₂ : ℝ) ^ 2)
    (χ (radius / N) : ℂ) * f (k₁, k₂, ξ) * Complex.exp ((phase : ℂ) * Complex.I)

noncomputable def outputNorm (χ : ℝ → ℝ) (N : ℕ) (f : Frequency → ℂ) : ENNReal :=
  eLpNorm (evolve χ N f) (10 / 3) spacetimeMeasure

/-- Theorem 1.1, both bounds at the hyperbolic critical exponent. -/
theorem main :
    ∀ χ : ℝ → ℝ, IsCutoff χ → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ j : ℕ, 1 ≤ j →
        let N : ℕ := 2 ^ j
        let growth : ℝ := (N : ℝ) ^ (1 / 5 : ℝ)
        (∀ f : Frequency → ℂ, MemLp f 2 frequencyMeasure →
          outputNorm χ N f ≤ ENNReal.ofReal (C * growth) * eLpNorm f 2 frequencyMeasure) ∧
        ∃ f : Frequency → ℂ, MemLp f 2 frequencyMeasure ∧ eLpNorm f 2 frequencyMeasure = 1 ∧
          ENNReal.ofReal (c * growth) ≤ outputNorm χ N f := by
  sorry

end OMA.S_arxiv_2609_30437
