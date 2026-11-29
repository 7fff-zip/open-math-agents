import Mathlib

/-!
# Larman points conjecture (generalized Bezdek conjecture)

Source: https://arxiv.org/abs/2307.09585
Credit: @max-otc

Claim: for n ≥ 3 and a convex body K in ℝ^n, if K has a Larman point that is not a revolution point,
then K is an ellipsoid or a body of revolution.
Conventions: a hyperplane through p is given by a unit normal v. An (n-2)-plane of symmetry of the section
is the intersection of the hyperplane with a hyperplane Q with unit normal u ⊥ v, passing through q in the
section hyperplane; the symmetry is the reflection of ℝ^n in Q. A revolution point is a Larman point where,
for every section, such a symmetry plane can be chosen through p itself.
Body of revolution: invariant under all linear isometries fixing some axis line pointwise.
Ellipsoid: preimage of the closed unit ball under an affine bijection.
-/

namespace OMA.S_arxiv_2307_09585

/-- Convex body: convex, compact, with nonempty interior. -/
def IsConvexBody {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- Reflection of the section `K ∩ {x | ⟪x-p,v⟫ = 0}` in the hyperplane through `q` with unit normal `u`
(with `u ⊥ v`, `q` in the section hyperplane) preserves `K`. -/
def IsSectionSym {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (p v u q : EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖u‖ = 1 ∧ inner ℝ u v = 0 ∧ inner ℝ (q - p) v = 0 ∧
    ∀ x ∈ K, inner ℝ (x - p) v = 0 → x - (2 * inner ℝ (x - q) u) • u ∈ K

/-- Larman point. -/
def IsLarman {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  p ∈ interior K ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ u q, IsSectionSym K p v u q

/-- Revolution point: Larman point whose symmetry planes can be chosen through p. -/
def IsRevolutionPt {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsLarman K p ∧ ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → ∃ u, IsSectionSym K p v u p

/-- Ellipsoid. -/
def IsEllipsoid {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin n)) (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
    K = {x | ‖A (x - c)‖ ≤ 1}

/-- Body of revolution about some axis line. -/
def IsBodyOfRevolution {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (a w : EuclideanSpace ℝ (Fin n)), ‖w‖ = 1 ∧
    ∀ T : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), T w = w →
      ∀ x, x ∈ K ↔ a + T (x - a) ∈ K

theorem main : ∀ n : ℕ, 3 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsConvexBody K →
    ∀ p, IsLarman K p → ¬ IsRevolutionPt K p → IsEllipsoid K ∨ IsBodyOfRevolution K := by
  sorry

end OMA.S_arxiv_2307_09585
