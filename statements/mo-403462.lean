import Mathlib

/-! MathOverflow question 403462: https://mathoverflow.net/questions/403462 -/

namespace OMA.S_mo_403462

open Matrix

abbrev V (d : ℕ) := Fin d → ℝ
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def generator {d : ℕ} (h : V d) : M d × V d := (vecMulVec h h, h)

def hull (d : ℕ) : PointedCone ℝ (M d × V d) :=
  PointedCone.hull ℝ (Set.range generator)

/-- The free entry at (none,none) is a single real scalar. Thus membership
is equivalent to positive semidefinite completion of the augmented matrix.
The zero-matrix slice shows that the proposed product is too large. -/
theorem main : ∀ (d : ℕ) (A : M d) (v : V d),
    (((A,v) ∈ hull d) ↔ ∃ B : Matrix (Option (Fin d)) (Option (Fin d)) ℝ,
      B.PosSemidef ∧ (∀ i j, B (some i) (some j) = A i j) ∧
      (∀ i, B (some i) none = v i)) ∧
    (((0 : M d),v) ∈ hull d ↔ v = 0) := by sorry

end OMA.S_mo_403462
