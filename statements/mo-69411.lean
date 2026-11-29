import Mathlib

/-!
# Bounding the real part of a polynomial root

Source: https://mathoverflow.net/questions/69411
Credit: @marcusbuffett

The second clause addresses the author's clarification about polynomials convex and increasing on the positive real half-line.
-/

namespace OMA.S_mo_69411

theorem main :
    (∀ p : Polynomial ℝ, p ≠ 0 → ∀ z : ℂ,
      (p.map (algebraMap ℝ ℂ)).IsRoot z →
        z.re ≤ ((p.map (algebraMap ℝ ℂ)).cauchyBound : ℝ)) ∧
    ∃ p : Polynomial ℝ, ConvexOn ℝ (Set.Ioi 0) p.eval ∧
      StrictMonoOn p.eval (Set.Ioi 0) ∧ (∃! x : ℝ, 0 < x ∧ p.IsRoot x) ∧
      ∃ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z ∧ z.im ≠ 0 ∧ 0 < z.re := by sorry

end OMA.S_mo_69411
