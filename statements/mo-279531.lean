import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA.S_mo_279531

/-- Directional sub-Gaussian MGF bound with variance proxy `c`. -/
def DirectionalMGF {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (c : NNReal) (X : Ω → Fin n → ℝ) : Prop :=
  ∀ a : Fin n → ℝ, HasSubgaussianMGF (fun ω => a ⬝ᵥ X ω)
    (c * ∑ i, ‖a i‖₊ ^ 2) μ

-- Source https://mathoverflow.net/questions/279531.
-- The directional MGF assumptions alone imply an exponential tail bound.
theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (c : NNReal) (X Y : Ω → Fin n → ℝ)
      (_ : DirectionalMGF μ c X) (_ : DirectionalMGF μ c Y)
      (t : ℝ), 0 ≤ t →
        μ.real {ω | t < |X ω ⬝ᵥ Y ω|} ≤
          min 1 (4 * n * Real.exp (-t / (2 * n * (c : ℝ)))) := by sorry

end OMA.S_mo_279531
