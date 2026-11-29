import Mathlib

/-!
# Blowing up spheres in a face centered cubic (fcc) packing geometry just enough to cover the volume of the lattice

Source: https://mathoverflow.net/questions/132182
Credit: @Aryan-Poonacha

-/

namespace OMA.S_mo_132182

/-- Squared Euclidean distance to the integer combination with coefficients i, j, k
of the three basis vectors in the source. -/
def sqDist (x y z : ℝ) (i j k : ℤ) : ℝ :=
  (x - ((-i + j : ℤ) : ℝ)) ^ 2 + (y - ((-i - j + k : ℤ) : ℝ)) ^ 2 +
    (z - ((-k : ℤ) : ℝ)) ^ 2

/-- The source update identifies covering with covering all of Euclidean three-space. -/
theorem main : IsLeast {r : ℝ | 0 ≤ r ∧ ∀ x y z : ℝ,
    ∃ i j k : ℤ, sqDist x y z i j k ≤ r ^ 2} 1 := by
  sorry

end OMA.S_mo_132182
