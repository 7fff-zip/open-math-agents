import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Higher-order convexity

Source: https://mathoverflow.net/questions/443469 (Dattier, 25 March 2023).
Credit: @yhay81

For `f ∈ C^∞(ℝ)` the question recalls that `f' ≥ 0` is equivalent to a condition that makes
sense for every real function (`f` is nondecreasing), and likewise `f'' ≥ 0` (`f` is convex).
It asks, for `n > 2`, for such a condition `C(n, f)` with `f^(n) ≥ 0 ↔ C(n, f)`. The answer on
the source page proposes the condition `∀ h > 0, Δ_h^n f ≥ 0`, where
`Δ_h f (x) = f (x + h) - f x` is the forward difference (Mathlib's `fwdDiff h`) and `Δ_h^n` is
its `n`-th iterate. This file states that this condition works: for every smooth `f : ℝ → ℝ`
and every `n` (in particular every `n > 2`), `f^(n) ≥ 0` everywhere if and only if
`Δ_h^n f ≥ 0` everywhere for every `h > 0`.

Not stated: whether other natural conditions exist; the question asks only for an example.
-/

namespace OMA.S_mo_443469

/-- For smooth `f`, `f^(n) ≥ 0` everywhere iff all `n`-th forward differences with step `h > 0`
are nonnegative. -/
theorem main :
    ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      ((∀ x : ℝ, 0 ≤ iteratedDeriv n f x) ↔
        ∀ h : ℝ, 0 < h → ∀ x : ℝ, 0 ≤ (fwdDiff h)^[n] f x) := by
  sorry

end OMA.S_mo_443469
