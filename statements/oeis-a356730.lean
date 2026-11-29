import Mathlib

/-!
# OEIS A356730

Conductor of the elliptic curve y^2 = x^3 + n. Offset 1.

Conjecture: none in the entry. The definition is the listed data a(1..37), not the conductor.
-/

namespace OMA.S_oeis_a356730

/-- Listed OEIS terms a(1..37). -/
def a (n : ℕ) : ℕ :=
  [36, 1728, 3888, 108, 2700, 15552, 21168, 576, 972, 14400, 52272, 3888, 18252,
   84672, 97200, 27, 10404, 15552, 51984, 2700, 47628, 209088, 228528, 15552, 2700,
   97344, 144, 7056, 90828, 388800, 415152, 1728, 117612, 499392, 176400, 972, 4].getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 37 → 0 < a n := by
  sorry

end OMA.S_oeis_a356730
