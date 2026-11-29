import Mathlib

/-!
# Does using continued fractions work to give a homeomorphism ℚ⁺ → (ℚ⁺)²?

Source: https://mathoverflow.net/questions/338523

To build an explicit homeomorphism `ℚ → ℚ²`, the question first proposes the homeomorphism
`f : ℚ⁺ → ℚ`, `f(x) = (x - 1)³ / x`, where `ℚ⁺` is the space of positive rationals with the
subspace topology, and then a continued-fraction interleaving map `ℚ⁺ → (ℚ⁺)²`, and asks
whether this makes sense. This file states that the first step fails: no homeomorphism
`ℚ⁺ ≃ₜ ℚ` is given by `x ↦ (x - 1)³ / x`.
-/

namespace OMA.S_mo_338523

theorem main : ¬ ∃ φ : {x : ℚ // 0 < x} ≃ₜ ℚ, ∀ x, φ x = ((x : ℚ) - 1) ^ 3 / x := by
  sorry

end OMA.S_mo_338523
