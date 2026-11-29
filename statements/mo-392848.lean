import Mathlib

/-!
Distinct fibers of a surjection are disjoint, so the quotient by overlap is Z itself.
The infimum distance is a metric exactly when each pair of distinct fibers admits
a real-valued separating function on Z whose pullback is 1-Lipschitz and whose
increment attains their infimum distance. This tests only real functions on the
original metric space and does not assume a triangle inequality on Z.

Source: https://mathoverflow.net/questions/392848
-/

namespace OMA.S_mo_392848

def values {X Z : Type} [MetricSpace X] (f : X → Z) (a b : Z) : Set ℝ :=
  {r | ∃ x y, f x = a ∧ f y = b ∧ dist x y = r}

noncomputable def gap {X Z : Type} [MetricSpace X] (f : X → Z) (a b : Z) : ℝ :=
  sInf (values f a b)

theorem main : ∀ (X Z : Type) [MetricSpace X] (f : X → Z), Function.Surjective f →
    (∀ a b : Z, (∃ x : X, f x = a ∧ f x = b) ↔ a = b) ∧
    ((∃ m : MetricSpace Z, m.dist = gap f) ↔
      ∀ a b : Z, a ≠ b → ∃ u : Z → ℝ,
        (∀ x y : X, |u (f x) - u (f y)| ≤ dist x y) ∧
        u a < u b ∧ u b - u a = gap f a b) := by sorry

end OMA.S_mo_392848
