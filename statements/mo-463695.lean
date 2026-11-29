import Mathlib

/-! MathOverflow 463695. A distance admits a dominating metric precisely when
the space has an increasing exhaustion by sets of controlled diameter.
Radius-n balls in any dominating metric give the normalization 2n. -/
namespace OMA.S_mo_463695

theorem main : ∀ (X : Type*) (d : X → X → ℝ),
    (∀ x, d x x = 0) → (∀ x y, d x y = d y x) → (∀ x y, 0 ≤ d x y) →
    ((∃ m : MetricSpace X, ∀ x y, d x y ≤ m.dist x y) ↔
     ∃ S : ℕ → Set X, Monotone S ∧ (∀ x, ∃ n, x ∈ S n) ∧
       ∀ n, ∀ x ∈ S n, ∀ y ∈ S n, d x y ≤ 2 * (n : ℝ)) := by sorry

end OMA.S_mo_463695
