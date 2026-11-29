import Mathlib

/-!
# Bounds on all derivatives of smooth interval cutoffs
Source: https://mathoverflow.net/questions/433049
-/

open Filter MeasureTheory

namespace OMA.S_mo_433049

theorem main : ∀ a b : ℝ, a ≤ b →
    ¬ ∃ (T : ℝ) (C : ℕ → ℝ), 0 < T ∧ (∀ n, 0 < C n) ∧
      ∀ᶠ P : ℝ in atTop, ∃ w : ℝ → ℝ,
        ContDiff ℝ ⊤ w ∧
        Function.support w ⊆ Set.Icc (a - 1 / P) (b + 1 / P) ∧
        (∀ x ∈ Set.Icc a b, 1 ≤ w x) ∧
        (∀ n, Integrable (fun x ↦ |iteratedDeriv n w x|) ∧
          (∫ x : ℝ, |iteratedDeriv n w x|) ≤ C n * P ^ T) := by sorry

end OMA.S_mo_433049
