import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm

/-!
# Two completely different norms on a unital algebra!

Source: https://mathoverflow.net/questions/418736 (ABB, 23 March 2022).
Credit: @yhay81

The question asks whether there is a unital normed algebra `(A, ‖·‖)` with another norm `‖·‖₁`
such that `(A, ‖·‖₁)` is a unital normed algebra with the same unit, and every element of the
intersection `{x : ‖x - 1‖ < 1} ∩ {x : ‖x - 1‖₁ < 1}` is of the form `α • 1` with `α` a complex
number and `0 < |α| ≤ 1`.

This is stated as asked, for complex algebras. A norm making `A` a normed algebra is an
`AlgebraNorm ℂ A`: a submultiplicative norm on the ring `A` with `‖α • x‖ = |α| ‖x‖`. Unital
means the norm of the unit is `1`. Both norms live on the same algebra (same operations and
the same unit), and the second norm is required to differ from the first.
-/

namespace OMA.S_mo_418736

/-- There is a complex algebra `A` with two different unital algebra norms `N₁`, `N₂` such that
every `x` with `N₁ (x - 1) < 1` and `N₂ (x - 1) < 1` is `α • 1` for some `α` with
`0 < |α| ≤ 1`. -/
theorem main :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℂ A) (N₁ N₂ : AlgebraNorm ℂ A),
      N₁ ≠ N₂ ∧ N₁ 1 = 1 ∧ N₂ 1 = 1 ∧
        ∀ x : A, N₁ (x - 1) < 1 → N₂ (x - 1) < 1 →
          ∃ α : ℂ, 0 < ‖α‖ ∧ ‖α‖ ≤ 1 ∧ x = α • (1 : A) := by
  sorry

end OMA.S_mo_418736
