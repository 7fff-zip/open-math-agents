import Mathlib

/-!
# Replacing a 2-fold cover by n rectangles with a partition into at most n rectangles

Source: https://mathoverflow.net/questions/195054

Credit: @max-otc

Claim: if n rectangles cover every point of their union exactly twice (boundary points excluded), then the union can be partitioned into at most n rectangles. The asker expects the answer yes.
Conventions: rectangles are axis-parallel and nondegenerate, as the asker says is easy to assume. A partition means rectangles with pairwise disjoint interiors whose closed union equals the closed union of the originals.
Not stated here: the question about other multiplicities than 2 and 1.
-/

namespace OMA.S_mo_195054

/-- An axis-parallel rectangle `[a,b] × [c,d]`. -/
structure Rect where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

/-- Nondegenerate rectangle. -/
def Rect.Nondeg (r : Rect) : Prop := r.a < r.b ∧ r.c < r.d

/-- The open rectangle. -/
def Rect.inter (r : Rect) : Set (ℝ × ℝ) :=
  {p | r.a < p.1 ∧ p.1 < r.b ∧ r.c < p.2 ∧ p.2 < r.d}

/-- The closed rectangle. -/
def Rect.clos (r : Rect) : Set (ℝ × ℝ) :=
  {p | r.a ≤ p.1 ∧ p.1 ≤ r.b ∧ r.c ≤ p.2 ∧ p.2 ≤ r.d}

/-- If n rectangles cover each non-boundary point of their union exactly twice,
then the union is partitioned by at most n rectangles. -/
theorem main : ∀ (n : ℕ) (R : Fin n → Rect), (∀ i, (R i).Nondeg) →
    (∀ p : ℝ × ℝ, (∀ i, p ∉ (R i).clos \ (R i).inter) → (∃ i, p ∈ (R i).clos) →
      {i : Fin n | p ∈ (R i).inter}.ncard = 2) →
    ∃ m ≤ n, ∃ S : Fin m → Rect, (∀ j, (S j).Nondeg) ∧
      (∀ j k, j ≠ k → Disjoint (S j).inter (S k).inter) ∧
      (⋃ j, (S j).clos) = ⋃ i, (R i).clos := by
  sorry

end OMA.S_mo_195054
