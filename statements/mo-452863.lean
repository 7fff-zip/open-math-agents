import Mathlib

/-! MathOverflow question 452863: https://mathoverflow.net/questions/452863 -/

namespace OMA.S_mo_452863

open MeasureTheory

universe u

noncomputable def mean {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (p f : Ω → ℝ) : ℝ := ∫ x, f x * p x ∂μ

/-- Total variation distance of two probability densities with respect to μ. -/
noncomputable def tv {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (p q : Ω → ℝ) : ℝ :=
  (∫ x, |p x - q x| ∂μ) / 2

def masses (e : ℝ) (b : Bool) : ℝ := if b then e else 1-e

/-- Finite second moments replace the supremum bound for unbounded tests.
Even for the fixed smooth convex test x ↦ x², any fixed positive TV
distance allows arbitrarily large expectation gaps on two-point laws. -/
theorem main : (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (p q f : Ω → ℝ),
    (∀ᵐ x ∂μ, 0 ≤ p x ∧ 0 ≤ q x) → Integrable p μ → Integrable q μ →
    (∫ x, p x ∂μ) = 1 → (∫ x, q x ∂μ) = 1 →
    Integrable (fun x => f x * p x) μ → Integrable (fun x => f x * q x) μ →
    Integrable (fun x => f x ^ 2 * (p x + q x)) μ →
    (mean μ p f - mean μ q f)^2 ≤
      2 * tv μ p q * ∫ x, f x ^ 2 * (p x + q x) ∂μ) ∧
    (∀ e : ℝ, 0 < e → e ≤ 1 → tv Measure.count (masses 0) (masses e) = e ∧
      ∀ K : ℝ, ∃ X : Bool → ℝ, Function.Injective X ∧
        K < |mean Measure.count (masses 0) (fun b => (X b)^2) -
          mean Measure.count (masses e) (fun b => (X b)^2)|) := by sorry

end OMA.S_mo_452863
