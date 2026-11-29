import Mathlib

/-!
# When is `C A C⁻¹` bounded for `C` Hilbert-Schmidt?

Source: https://mathoverflow.net/questions/180419 (2014).
Credit: @yhay81

Given a self-adjoint, positive definite Hilbert-Schmidt operator `C` and a self-adjoint, bounded
and positive operator `A`, both acting on a separable Hilbert space `H`, is
`B = C A C⁻¹` a bounded operator on `H` too?

Here `H` is a separable complex Hilbert space. `C` positive definite means `re ⟪C x, x⟫ > 0`
for every `x ≠ 0`, so `C` is injective and `C⁻¹` is defined on the range of `C`. `C` is
Hilbert-Schmidt when `∑ ‖C (b i)‖²` converges for some Hilbert basis `b`. The operator `B` is
defined on the range of `C` by `B (C x) = C (A x)`, and it is bounded when
`‖C (A x)‖ ≤ M ‖C x‖` for some constant `M` and every `x` (then, and only then, it extends to a
bounded operator on the closure of its domain, which is all of `H`).

Not stated here: the follow-up request for conditions on `A` that would make `B` bounded.
-/

namespace OMA.S_mo_180419

open scoped InnerProductSpace

/-- `C` is Hilbert-Schmidt: `∑ ‖C (b i)‖²` converges for some Hilbert basis `b` of `H`. -/
def IsHilbertSchmidt {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (C : H →L[ℂ] H) : Prop :=
  ∃ (ι : Type) (b : HilbertBasis ι ℂ H), Summable fun i => ‖C (b i)‖ ^ 2

/-- For every self-adjoint positive definite Hilbert-Schmidt `C` and every self-adjoint bounded
positive `A` on a separable Hilbert space, `C A C⁻¹` is bounded on its domain. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [TopologicalSpace.SeparableSpace H] (C A : H →L[ℂ] H),
      IsSelfAdjoint C → (∀ x : H, x ≠ 0 → 0 < RCLike.re ⟪C x, x⟫_ℂ) → IsHilbertSchmidt C →
      IsSelfAdjoint A → (∀ x : H, 0 ≤ RCLike.re ⟪A x, x⟫_ℂ) →
      ∃ M : ℝ, ∀ x : H, ‖C (A x)‖ ≤ M * ‖C x‖ := by
  sorry

end OMA.S_mo_180419
