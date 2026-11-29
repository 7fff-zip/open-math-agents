import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Bounded linear operator on a normed space with bounded inverse and dense range

Source: https://mathoverflow.net/questions/414194 (shepherd, 19 January 2022).
Credit: @yhay81

The question asks whether there is a bounded linear operator `T` on a normed space `X` that is
one-to-one, has dense range `R_T`, has a bounded inverse `T⁻¹ : R_T → X`, and is not surjective.
(For a Banach space `X` this is impossible, since `R_T` is then closed.)

This first question is stated here, for real normed spaces. A bounded inverse on the range
means `‖x‖ ≤ C ‖T x‖` for some constant `C` and all `x`.

Not stated here: the question's rephrasing asking for a normed space that is isometrically
isomorphic to a proper dense subspace of itself (the special case where `T` is an isometry).
-/

namespace OMA.S_mo_414194

/-- There is a real normed space `X` with a bounded, injective, non-surjective linear operator
`T : X → X` whose range is dense and whose inverse on the range is bounded. -/
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (T : X →L[ℝ] X),
      Function.Injective T ∧ Dense (Set.range T) ∧ (∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖T x‖) ∧
        ¬ Function.Surjective T := by
  sorry

end OMA.S_mo_414194
