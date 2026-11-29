import Mathlib

/-!
# A288758: Floor of the volume of the "monic slice" of the d-th Chern-Vaaler star body.

Source: https://oeis.org/A288758
Credit: @sobrien032

The degree index starts at 1 (OEIS offset 1,1). The volume is the d-dimensional volume of the
set of real monic polynomials of degree d with Mahler measure at most 1, in the coordinates
given by their d non-leading coefficients. We use the exact rational volume formula from the
entry's Mathematica and PARI programs, also given by equation (2-5) of Grizzard and Gunther
at T = 1. With e = floor((d - 1)/2), the product runs from j = 1 through e and the sum
from j = 0 through e. The j = 0 term is omitted in the displayed OEIS formula but is required
by the published formula and the listed values, including volume 2 at d = 1. The empty
product is 1. The ratios and signed sum are rational, and the exponents are nonnegative
integers for d ≥ 1. The term a(d) is the integer floor of the volume.

"Unimodal: increases from 2 to a maximum of 8, then decreases to 0 = a(d) for d >= 15 (conjectured)."
The listed plateaus give the weak sense of unimodality. The statement asks for a peak index
without specifying it. The entry makes no other conjecture.
-/

namespace OMA.S_oeis_a288758

/-- The rational base associated with product index j ≥ 1. -/
def volumeFactor (j : ℕ) : ℚ := (2 * (j : ℚ)) / (2 * (j : ℚ) + 1)

/-- The exact monic-slice volume in degree d ≥ 1. The product uses j + 1 to start at 1. -/
def sliceVolume (d : ℕ) : ℚ :=
  let e := (d - 1) / 2
  2 ^ (d - e) / (e.factorial : ℚ) *
    (∏ j ∈ Finset.range e, volumeFactor (j + 1) ^ (d - 2 * (j + 1))) *
    (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ j * ((d : ℚ) - 2 * (j : ℚ)) ^ e *
      (e.choose j : ℚ))

/-- A288758(d) for d ≥ 1. -/
def a (d : ℕ) : ℤ := ⌊sliceVolume d⌋

theorem main :
    a 1 = 2 ∧
      (∃ p : ℕ, 1 ≤ p ∧ a p = 8 ∧
        (∀ d : ℕ, 1 ≤ d → d < p → a d ≤ a (d + 1)) ∧
        (∀ d : ℕ, p ≤ d → a (d + 1) ≤ a d)) ∧
      (∀ d : ℕ, 15 ≤ d → a d = 0) := by
  sorry

end OMA.S_oeis_a288758
