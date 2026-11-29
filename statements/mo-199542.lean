import Mathlib

/-!
# Tails of an integrable strictly decreasing function

Source: https://mathoverflow.net/questions/199542

Question (MathOverflow 199542). If `f : ℝ₊ → [0, 1]` is a strictly decreasing function and `f` is
integrable, does it necessarily hold that `f⁻¹(1/t) = o(t)` (as `t → ∞`)?

`main` states that the answer is yes.

Translation choices:
* `ℝ₊` is the open half-line `(0, ∞)`; `f` is a real function whose values on `(0, ∞)` lie in
  `[0, 1]`, strictly decreasing on `(0, ∞)` and Lebesgue integrable on `(0, ∞)`.
* `f` is injective on `(0, ∞)`, so `f⁻¹(1/t)` is the unique `x > 0` with `f x = 1/t` (when such an
  `x` exists; `f` need not be continuous, so `1/t` need not be a value of `f`).
* `f⁻¹(1/t) = o(t)` is stated with `ε`: for every `ε > 0`, for all sufficiently large `t`, every
  `x > 0` with `f x = 1/t` satisfies `x ≤ ε t`.
-/

namespace OMA.S_mo_199542

/-- An integrable, strictly decreasing `f : (0, ∞) → [0, 1]` satisfies `f⁻¹(1/t) = o(t)`. -/
theorem main : ∀ f : ℝ → ℝ, StrictAntiOn f (Set.Ioi 0) →
    (∀ x ∈ Set.Ioi (0 : ℝ), f x ∈ Set.Icc (0 : ℝ) 1) →
    MeasureTheory.IntegrableOn f (Set.Ioi 0) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ t in Filter.atTop,
      ∀ x ∈ Set.Ioi (0 : ℝ), f x = 1 / t → x ≤ ε * t := by
  sorry

end OMA.S_mo_199542
