import Mathlib

/-! MathOverflow question 285498: https://mathoverflow.net/questions/285498 -/

namespace OMA.S_mo_285498

open MeasureTheory
open scoped ENNReal

/-- With equal class probabilities, an observation classified true contributes
the class-false density to the error, and conversely. -/
noncomputable def errorProb {d : ℕ} (p₀ p₁ : (Fin d → ℝ) → ℝ≥0∞)
    (rule : (Fin d → ℝ) → Bool) : ℝ≥0∞ :=
  (∫⁻ x, if rule x = true then p₀ x else p₁ x) / 2

/-- The maximum likelihood decision based on X performs at least as well as
every decision based on f(X), including the maximum likelihood rule there. -/
theorem main : ∀ (d k : ℕ), d < k →
    ∀ (p₀ p₁ : (Fin d → ℝ) → ℝ≥0∞), Measurable p₀ → Measurable p₁ →
    (∫⁻ x, p₀ x) = 1 → (∫⁻ x, p₁ x) = 1 →
    ∀ (f : (Fin d → ℝ) → (Fin k → ℝ)), Measurable f →
    ∀ rule : (Fin k → ℝ) → Bool, Measurable rule →
    errorProb p₀ p₁ (fun x => decide (p₀ x ≤ p₁ x)) ≤ errorProb p₀ p₁ (rule ∘ f) := by sorry

end OMA.S_mo_285498
