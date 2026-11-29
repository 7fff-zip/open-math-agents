import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# What quantities are conserved under a general gradient flow?

Source: https://mathoverflow.net/questions/375281 (dohmatob, 30 October 2020)

Credit: @yhay81

For a continuously differentiable `L : ℝ^N → ℝ`, consider the gradient flow
`X' t = -∇ L (X t)`. The question asks whether there is always a nontrivial scalar quantity
that stays constant along every trajectory of the flow.

Here `ℝ^N` is `EuclideanSpace ℝ (Fin N)` with `N ≥ 1` (for `N = 0` every function is
constant), "continuously differentiable" is `ContDiff ℝ 1 L`, and a nontrivial scalar
quantity is a continuous, nonconstant `F : ℝ^N → ℝ` with `F (X s) = F (X t)` for all `s`, `t`
and every trajectory `X : ℝ → ℝ^N` defined for all times. Continuity of `F` is an
interpretation: the answer on MathOverflow uses it, and without it indicator functions of
invariant sets such as `{0}` would be conserved for some flows.
-/

namespace OMA.S_mo_375281

theorem main :
    ∀ N : ℕ, 1 ≤ N → ∀ L : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 1 L →
      ∃ F : EuclideanSpace ℝ (Fin N) → ℝ, Continuous F ∧ (∃ x y, F x ≠ F y) ∧
        ∀ X : ℝ → EuclideanSpace ℝ (Fin N),
          (∀ t, HasDerivAt X (-(gradient L (X t))) t) → ∀ s t, F (X s) = F (X t) := by
  sorry

end OMA.S_mo_375281
