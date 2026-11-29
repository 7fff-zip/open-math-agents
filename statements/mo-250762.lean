import Mathlib

/-!
# A trigonometric inequality on a quadric arc

Source: https://mathoverflow.net/questions/250762
Credit: @jarrettbranch

The question asks to prove
`f(x, y) = arccos((x-y)/K) - arccos((x-y)/K + y) - (y/x) arccos(1 - y^2) ≥ 0`
under the constraints: `K ≥ 2` is an integer, `(K-1)y^2 + x^2 - K = 0`, `1 ≤ x ≤ √K`, `0 ≤ y ≤ 1`
(with equality only at `x = y = 1` and at `x = √K, y = 0`). It is proven for `K = 2` and supported
numerically.

Conventions:
* `arccos` is `Real.arccos`. The equality cases are not formalized; `main` states the inequality.
-/

namespace OMA.S_mo_250762

/-- The function `f`. -/
noncomputable def f (K x y : ℝ) : ℝ :=
  Real.arccos ((x - y) / K) - Real.arccos ((x - y) / K + y) - y / x * Real.arccos (1 - y ^ 2)

/-- The inequality of mo-250762. -/
theorem main : ∀ (K : ℕ) (x y : ℝ), 2 ≤ K → ((K : ℝ) - 1) * y ^ 2 + x ^ 2 - K = 0 → 1 ≤ x →
    x ≤ Real.sqrt K → 0 ≤ y → y ≤ 1 → 0 ≤ f K x y := by
  sorry

end OMA.S_mo_250762
