import Mathlib

/-!
# A symmetric functional inequality

Source: https://mathoverflow.net/questions/331875
Credit: @marcusbuffett

The question asks for a general description of the functions f on [0, 1] with
f(xy) ≤ y f(x) + x f(y) for all x, y in [0, 1] (the asker also assumes f ≥ 0, f(0) = 0,
f(1) = 1 and f continuously differentiable on (0, 1)).

The general solution, given in a comment by Pietro Majer: f satisfies the inequality exactly
when g(t) = e^(-t) f(e^t) is subadditive on (-∞, 0]. Of the asker's side conditions only
f(0) = 0 is needed, so the statement assumes only that; the others restrict which subadditive
g occur but do not change the description.
-/

namespace OMA.S_mo_331875

theorem main : ∀ f : ℝ → ℝ, f 0 = 0 →
    ((∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, f (x * y) ≤ y * f x + x * f y) ↔
      (∀ s ≤ (0 : ℝ), ∀ t ≤ (0 : ℝ), Real.exp (-(s + t)) * f (Real.exp (s + t)) ≤
        Real.exp (-s) * f (Real.exp s) + Real.exp (-t) * f (Real.exp t))) := by
  sorry

end OMA.S_mo_331875
