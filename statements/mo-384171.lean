import Mathlib

/-! MathOverflow 384171. A sufficient condition is that the derivative
have only finitely many zeros in the interior of the interval. -/
namespace OMA.S_mo_384171

theorem main :
    ∀ (a b : ℝ) (f : ℝ → ℝ), a ≤ b → ContDiffOn ℝ 1 f (Set.Icc a b) →
      (∀ x ∈ Set.Icc a b, 0 ≤ f x) → (∃ x ∈ Set.Icc a b, f x ≠ 0) →
      {x ∈ Set.Ioo a b | deriv f x = 0}.Finite →
      {x ∈ Set.Icc a b | f x = 0}.Finite := by sorry

end OMA.S_mo_384171
