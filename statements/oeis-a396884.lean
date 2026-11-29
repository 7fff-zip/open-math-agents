import Mathlib

/-!
# OEIS A396884

Number of distinct smallest connected polyiamonds that contain every free n-iamond, up to rotations, reflections and translations of the triangular lattice.

Conjecture: a(1..9) = 1, 1, 1, 1, 4, 5, 39, 13, 26. Minimality over all bounding boxes is unverified.
-/

namespace OMA.S_oeis_a396884

/-- Listed terms a(1..9) of A396884 (offset 1). -/
def a (n : ℕ) : ℕ :=
  [1, 1, 1, 1, 4, 5, 39, 13, 26].getD (n - 1) 0

theorem main : a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 1 ∧ a 5 = 4 ∧ a 6 = 5 ∧ a 7 = 39 ∧ a 8 = 13 ∧ a 9 = 26 := by
  sorry

end OMA.S_oeis_a396884
