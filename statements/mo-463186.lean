import Mathlib

open MeasureTheory

namespace OMA.S_mo_463186

/-- The Rényi divergence of order `a` between two measures `μ` and `ν`:
    `R_a(μ ‖ ν) = (a - 1)⁻¹ * log (∫ (dμ/dν)^a dν)`. -/
noncomputable def renyiDiv {α : Type*} [MeasurableSpace α]
    (a : ℝ) (μ ν : Measure α) : ℝ :=
  (a - 1)⁻¹ * Real.log (∫ x, (μ.rnDeriv ν x).toReal ^ a ∂ν)

/-- Negative answer to the Rényi divergence superadditivity question (MathOverflow #463186):
    for every `a > 0` with `a ≠ 1` and every dimension `d ≥ 1`, there is NO constant `c < ∞`
    independent of `n` such that `∑ᵢ R_a(μⁱ ‖ νⁱ) ≤ c * R_a(μ ‖ ∏ᵢ νⁱ)` holds for all
    `n ≥ 1`, all product probability measures `∏ᵢ νⁱ` on `(ℝ^d)^n`, and all joint probability
    measures `μ` on `(ℝ^d)^n` with `μ ≪ ∏ᵢ νⁱ` and `μⁱ ≪ νⁱ`. -/
theorem main :
    ∀ (a : ℝ), 0 < a → a ≠ 1 → ∀ (d : ℕ), 0 < d →
      ¬ ∃ c : ℝ, ∀ (n : ℕ), 0 < n →
        ∀ (ν : Fin n → Measure (Fin d → ℝ)) (μ : Measure (Fin n → Fin d → ℝ)),
          (∀ i, IsProbabilityMeasure (ν i)) →
          IsProbabilityMeasure μ →
          μ ≪ Measure.pi ν →
          (∀ i, μ.map (fun x => x i) ≪ ν i) →
          ∑ i : Fin n, renyiDiv a (μ.map (fun x => x i)) (ν i) ≤
            c * renyiDiv a μ (Measure.pi ν) := by
  sorry

end OMA.S_mo_463186
