import Mathlib

/-!
# Large parallelograms in centrally symmetric convex regions

Source: https://math.stackexchange.com/questions/8921
Credit: @jarrettbranch

For a convex, centrally symmetric region `Q` of area `S`, let `S'` be the largest area of a
parallelogram inside `Q`. The question asks to prove the conjecture *S'/S ≥ 2/π*, with equality for
ellipses.

Conventions:
* `Q ⊆ ℝ × ℝ` is convex, compact, symmetric about the origin (`-x ∈ Q` for `x ∈ Q`), with
  non-empty interior; its area is the Lebesgue measure `volume Q`.
* A parallelogram with vertices `p, p+u, p+u+v, p+v` lies in `Q` iff its four vertices do (by
  convexity); its area is `|u₁v₂ - u₂v₁|`.
* `main` states the conjecture: some parallelogram in `Q` has area at least `(2/π)·area(Q)`.
-/

namespace OMA.S_mse_8921

open MeasureTheory

/-- The conjecture of mse-8921. -/
theorem main : ∀ Q : Set (ℝ × ℝ), Convex ℝ Q → IsCompact Q → (interior Q).Nonempty →
    (∀ x ∈ Q, -x ∈ Q) → ∃ p u v : ℝ × ℝ, p ∈ Q ∧ p + u ∈ Q ∧ p + u + v ∈ Q ∧ p + v ∈ Q ∧
      2 / Real.pi * (volume Q).toReal ≤ |u.1 * v.2 - u.2 * v.1| := by
  sorry

end OMA.S_mse_8921
