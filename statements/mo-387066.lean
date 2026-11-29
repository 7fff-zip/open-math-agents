import Mathlib

/-!
# Real analytic recursion

Source: https://mathoverflow.net/questions/387066
Credit: @marcusbuffett
-/

namespace OMA.S_mo_387066

theorem main :
    ∀ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ → (∀ x, x < f x) →
      ∃ g : ℝ → ℝ, AnalyticOnNhd ℝ g Set.univ ∧ ∀ x, g (x + 1) = f (g x) := by sorry

end OMA.S_mo_387066
