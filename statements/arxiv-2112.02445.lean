import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_2112_02445

def residual (V : ℤ → ℝ) (E : ℝ) (u : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  u (n + 1) + u (n - 1) + (V n - E) * u n

def essentialSpectrum (V : ℤ → ℝ) : Set ℝ :=
  {E | ∀ (R : ℕ) (ε : ℝ), 0 < ε →
    ∃ u : ℤ →₀ ℝ,
      (∀ n : ℤ, n.natAbs ≤ R → u n = 0) ∧
      (∑' n : ℤ, (u n) ^ 2) = 1 ∧
      (∑' n : ℤ, (residual V E u n) ^ 2) < ε ^ 2}

/-- Problem 1.2 for arbitrary bounded deterministic background and i.i.d. noise. -/
theorem main :
    ∀ (background : ℤ → ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν],
      (∃ C : ℝ, ∀ n : ℤ, |background n| ≤ C) →
      IsCompact ν.support →
      (∃ x ∈ ν.support, ∃ y ∈ ν.support, x ≠ y) →
      ∃ commonSpectrum : Set ℝ,
        (∀ᵐ ω : ℤ → ℝ ∂(Measure.infinitePi (fun _ : ℤ => ν)),
          essentialSpectrum (fun n => background n + ω n) = commonSpectrum) ∧
        ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ commonSpectrum := by
  sorry

end OMA.S_arxiv_2112_02445
