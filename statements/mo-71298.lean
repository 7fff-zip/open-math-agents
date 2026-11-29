import Mathlib

/-!
# Boundedness criterion for operators on mixed Lebesgue spaces
Source: https://mathoverflow.net/questions/71298

The four sum bounds use a common upper bound C. Its least possible
value is the maximum of the four suprema in the question.
-/

open scoped ENNReal

namespace OMA.S_mo_71298

abbrev Array₂ := ℤ → ℤ → ℂ
abbrev Kernel := ℤ → ℤ → ℤ → ℤ → ℂ

noncomputable def mixedNorm (p q : ℝ) (f : Array₂) : ℝ≥0∞ :=
  (∑' i : ℤ, (∑' j : ℤ, ‖f i j‖ₑ ^ p) ^ (q / p)) ^ (1 / q)

noncomputable def matrixApply (A : Kernel) (f : Array₂) : Array₂ :=
  fun i j ↦ ∑' k : ℤ × ℤ, A i j k.1 k.2 * f k.1 k.2

def sumBounds (A : Kernel) (C : ℝ≥0∞) : Prop :=
  (∀ i j, (∑' k : ℤ × ℤ, ‖A i j k.1 k.2‖ₑ) ≤ C) ∧
  (∀ i j, (∑' k : ℤ × ℤ, ‖A k.1 k.2 i j‖ₑ) ≤ C) ∧
  (∀ i j, (∑' k : ℤ × ℤ, ‖A k.1 j i k.2‖ₑ) ≤ C) ∧
  (∀ i j, (∑' k : ℤ × ℤ, ‖A i k.2 k.1 j‖ₑ) ≤ C)

theorem main : ¬ ∀ (p q : ℝ), 1 ≤ p → 1 ≤ q →
    ∀ (A : Kernel) (C : ℝ≥0∞), sumBounds A C →
      (∀ f, mixedNorm p q f < ⊤ → mixedNorm p q (matrixApply A f) < ⊤) →
      ∀ f, mixedNorm p q f < ⊤ →
        mixedNorm p q (matrixApply A f) ≤ C * mixedNorm p q f := by sorry

end OMA.S_mo_71298
