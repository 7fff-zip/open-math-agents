import Mathlib

/-!
# Convex reformulation of a two-mode optimization problem

Each mode has a convex upper image in the resource–objective plane. Optimizing over the convex hull of their union gives exactly the original attainable objective bounds, including both pure modes.

Source: https://mathoverflow.net/questions/200508
Credit: @marcusbuffett
-/

namespace OMA.S_mo_200508

/-- Simultaneous upper bounds on resource use and objective in one mode. -/
def upper {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ x, g x ≤ z.1 ∧ f x ≤ z.2}

theorem main : ∀ (n : ℕ) (f g₁ g₂ : (Fin n → ℝ) → ℝ),
    ConvexOn ℝ Set.univ f → ConvexOn ℝ Set.univ g₁ → ConvexOn ℝ Set.univ g₂ →
    ∀ t : ℝ,
      (∃ (p : ℝ) (x y : Fin n → ℝ), 0 ≤ p ∧ p ≤ 1 ∧
        p * g₁ x + (1 - p) * g₂ y ≤ 1 ∧ p * f x + (1 - p) * f y ≤ t) ↔
      ∃ z ∈ convexHull ℝ (upper f g₁ ∪ upper f g₂), z.1 ≤ 1 ∧ z.2 ≤ t := by sorry

end OMA.S_mo_200508
