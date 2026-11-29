import Mathlib

open MeasureTheory
open scoped ContDiff ENNReal

namespace OMA.S_arxiv_2404_01544

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Spacetime (n : ℕ) := ℝ × Space n

noncomputable def phase {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp (((2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I)

noncomputable def spatialFourier {n : ℕ} (f : Space n → ℝ) (ξ : Space n) : ℂ :=
  ∫ x : Space n, (f x : ℂ) * phase x (-ξ)

noncomputable def fractionalLaplacian {n : ℕ} (a : ℝ) (f : Space n → ℝ)
    (x : Space n) : ℝ :=
  (∫ ξ : Space n, (((2 * Real.pi * ‖ξ‖) ^ (2 * a) : ℝ) : ℂ) *
    spatialFourier f ξ * phase x ξ).re

noncomputable def timeDerivative {n : ℕ} (ψ : Spacetime n → ℝ) (z : Spacetime n) : ℝ :=
  deriv (fun t : ℝ => ψ (t, z.2)) z.1

noncomputable def timeMeasure (n : ℕ) : Measure (Spacetime n) :=
  (volume : Measure (Spacetime n)).restrict {z | 0 ≤ z.1}

def GlobalWeakSolution {n : ℕ} (σ δ p : ℝ) (u₁ : Space n → ℝ)
    (u : Spacetime n → ℝ) : Prop :=
  (∀ K : Set (Spacetime n), IsCompact K →
    MemLp u (ENNReal.ofReal p) ((timeMeasure n).restrict K)) ∧
  ∀ ψ : Spacetime n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    let source := fun z => |u z| ^ p * ψ z
    let timeTerm := fun z => u z * timeDerivative (timeDerivative ψ) z
    let spatialTerm := fun z : Spacetime n =>
      u z * fractionalLaplacian σ (fun x => ψ (z.1, x)) z.2
    let dispersionTerm := fun z : Spacetime n =>
      u z * fractionalLaplacian (2 * δ) (fun x => ψ (z.1, x)) z.2
    let dampingTerm := fun z : Spacetime n =>
      u z * fractionalLaplacian δ (fun x => timeDerivative ψ (z.1, x)) z.2
    Integrable source (timeMeasure n) ∧ Integrable timeTerm (timeMeasure n) ∧
    Integrable spatialTerm (timeMeasure n) ∧ Integrable dispersionTerm (timeMeasure n) ∧
    Integrable dampingTerm (timeMeasure n) ∧
    (∫ z, source z ∂(timeMeasure n)) =
      (∫ z, timeTerm z ∂(timeMeasure n)) +
      (∫ z, spatialTerm z ∂(timeMeasure n)) +
      (∫ z, dispersionTerm z ∂(timeMeasure n)) -
      2 * (∫ z, dampingTerm z ∂(timeMeasure n)) -
      ∫ x : Space n, u₁ x * ψ (0, x)

/-- Theorem 2.2, nonexistence in the strict blow-up exponent range. -/
theorem main :
    ∀ (n : ℕ) (σ δ p : ℝ) (u₁ : Space n → ℝ),
      1 ≤ σ → 0 < δ → δ < σ / 2 → 2 * δ < (n : ℝ) →
      1 < p → p < 1 + 4 * δ / ((n : ℝ) - 2 * δ) →
      Integrable u₁ → 0 < (∫ x : Space n, u₁ x) →
      ¬ ∃ u : Spacetime n → ℝ, GlobalWeakSolution σ δ p u₁ u := by
  sorry

end OMA.S_arxiv_2404_01544
