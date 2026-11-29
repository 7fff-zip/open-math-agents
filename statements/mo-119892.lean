import Mathlib

/-!
# Partitioning a closed disc into three congruent pieces

Source: https://mathoverflow.net/questions/119892
Credit: @jarrettbranch

The question: *Can a closed disc in the plane be partitioned into three disjoint sets which are
pair-wise isometric, i.e. each set is an image of the others under an isometry?*

Conventions:
* The plane is `EuclideanSpace ℝ (Fin 2)` and the disc is the closed unit ball about `0`. The three
  sets are pairwise disjoint and cover the disc; no regularity (measurability) is required.
* "Pairwise isometric" is stated as: the second and third sets are images of the first under
  isometries of the plane (onto maps preserving distance, `IsometryEquiv`); this implies the other
  pairs are isometric too.
* `main` states the affirmative answer (that such a partition exists).
-/

namespace OMA.S_mo_119892

/-- The plane. -/
abbrev P := EuclideanSpace ℝ (Fin 2)

/-- The question of mo-119892, stated as existence. -/
theorem main : ∃ A B C : Set P, A ∪ B ∪ C = Metric.closedBall 0 1 ∧ Disjoint A B ∧ Disjoint A C ∧
    Disjoint B C ∧ ∃ f g : P ≃ᵢ P, f '' A = B ∧ g '' A = C := by
  sorry

end OMA.S_mo_119892
