import Mathlib

/-!
# Symmetric dominance regions surrounding a Gaussian prime

Source: https://mathoverflow.net/questions/126066

The dominance region is the union of closed axis-parallel rectangles that
contain the center in their interior and contain no other Gaussian prime
in their interior. Reflection is about the vertical and horizontal lines through
the center.
-/

namespace OMA.S_mo_126066

def point (p : GaussianInt) : ℝ × ℝ :=
  (p.re, p.im)

def inside (left right bottom top : ℝ) (w : ℝ × ℝ) : Prop :=
  left < w.1 ∧ w.1 < right ∧ bottom < w.2 ∧ w.2 < top

def within (left right bottom top : ℝ) (w : ℝ × ℝ) : Prop :=
  left ≤ w.1 ∧ w.1 ≤ right ∧ bottom ≤ w.2 ∧ w.2 ≤ top

def dominance (z : GaussianInt) : Set (ℝ × ℝ) :=
  {w | ∃ left right bottom top : ℝ,
    inside left right bottom top (point z) ∧ within left right bottom top w ∧
    ∀ p : GaussianInt, Prime p → p ≠ z → ¬ inside left right bottom top (point p)}

theorem main :
    ∃ z : GaussianInt, z.re ≠ 0 ∧ z.im ≠ 0 ∧ Prime z ∧
      (∀ w : ℝ × ℝ, w ∈ dominance z ↔
        (2 * (z.re : ℝ) - w.1, w.2) ∈ dominance z) ∧
      (∀ w : ℝ × ℝ, w ∈ dominance z ↔
        (w.1, 2 * (z.im : ℝ) - w.2) ∈ dominance z) := by
  sorry

end OMA.S_mo_126066
