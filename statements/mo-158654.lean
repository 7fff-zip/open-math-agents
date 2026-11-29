import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Does this kind of integral equations have unique solution?

Source: https://mathoverflow.net/questions/158654
Credit: @marcusbuffett

The two pairs in the counterexample share the same normalization constant,
and their first densities differ even as densities modulo almost-everywhere equality.
-/

open MeasureTheory Set

namespace OMA.S_mo_158654

def IsDensity (f : ℝ → ℝ) : Prop :=
  Integrable f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x ∉ Icc (0 : ℝ) 1, f x = 0) ∧
    (∫ x, f x) = 1

def Satisfies (k c : ℝ) (φ f₁ f₂ : ℝ → ℝ) : Prop :=
  ∀ x, (∫ t in (0 : ℝ)..min ((1 - x) / (1 - k)) (x / k),
    c * f₁ (x + (1 - k) * t) * f₂ (x - k * t)) = φ x

theorem main :
    ∃ (k c : ℝ) (φ f₁ g₁ f₂ : ℝ → ℝ),
      k ∈ Ioo (0 : ℝ) 1 ∧ 0 < c ∧ IsDensity φ ∧ IsDensity f₁ ∧ IsDensity g₁ ∧
      IsDensity f₂ ∧ (¬ f₁ =ᵐ[volume] g₁) ∧
      Satisfies k c φ f₁ f₂ ∧ Satisfies k c φ g₁ f₂ := by
  sorry

end OMA.S_mo_158654
