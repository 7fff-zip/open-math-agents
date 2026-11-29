import Mathlib

/-!
# MO 452591: the unit square has no dissection into equal-perimeter rectangles of distinct areas

Source: https://mathoverflow.net/questions/452591
Credit: Sudharsan Rajendiran

The question recalls the problem whether a square can be cut into finitely many rectangles all
of the same perimeter but with pairwise different areas, and the guess (from the cited
reference) that the unit square cannot be so cut, at least when the dimensions of the pieces are
rational. We state this guess in its rational form: there is no dissection of the unit square into
`k ≥ 2` axis-parallel rectangles with rational dimensions, equal perimeters and pairwise distinct
areas (`k = 1`, the square itself, is excluded as trivial).

Conventions: piece `r` is `[x₀ r, x₁ r] × [y₀ r, y₁ r]` with `x₀ r < x₁ r`, `y₀ r < y₁ r`, contained
in `[0,1]^2`. A dissection means the pieces have pairwise disjoint interiors and their areas sum
to `1`; for finitely many closed rectangles inside the unit square this is equivalent to covering
it. In a dissection with rational dimensions all corner coordinates are rational, so coordinates
are taken in `ℚ`. Equal perimeters means `width + height` is the same for all pieces.
-/

namespace OMA.S_mo_452591

/-- The pieces `[x₀ r, x₁ r] × [y₀ r, y₁ r]` form a dissection of the unit square into
nondegenerate rectangles. -/
def IsDissection {k : ℕ} (x₀ x₁ y₀ y₁ : Fin k → ℚ) : Prop :=
  (∀ r, 0 ≤ x₀ r ∧ x₀ r < x₁ r ∧ x₁ r ≤ 1 ∧ 0 ≤ y₀ r ∧ y₀ r < y₁ r ∧ y₁ r ≤ 1) ∧
    (∀ r s, r ≠ s →
      ¬ (x₀ r < x₁ s ∧ x₀ s < x₁ r ∧ y₀ r < y₁ s ∧ y₀ s < y₁ r)) ∧
    ∑ r, (x₁ r - x₀ r) * (y₁ r - y₀ r) = 1

theorem main :
    ¬ ∃ k : ℕ, 2 ≤ k ∧ ∃ x₀ x₁ y₀ y₁ : Fin k → ℚ, IsDissection x₀ x₁ y₀ y₁ ∧
      (∀ r s, (x₁ r - x₀ r) + (y₁ r - y₀ r) = (x₁ s - x₀ s) + (y₁ s - y₀ s)) ∧
      (∀ r s, r ≠ s → (x₁ r - x₀ r) * (y₁ r - y₀ r) ≠ (x₁ s - x₀ s) * (y₁ s - y₀ s)) := by
  sorry

end OMA.S_mo_452591
