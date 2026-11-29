import Mathlib

/-!
# A241017: Sierpiński's S constant and Gramain's proposed value

Source: https://oeis.org/A241017
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a241017

/-- Sierpiński's S constant in the Gamma-function form recorded in A241017. -/
noncomputable def sierpinskiS : ℝ :=
  Real.log (4 * Real.pi ^ 3 * Real.exp (2 * Real.eulerMascheroniConstant) /
    Real.Gamma (1 / 4) ^ 4)

/-- The proposed value in A086058, given there in its computational formula.
Gramain's proposal for the Masser–Gramain constant was later disproved. -/
noncomputable def proposedDelta : ℝ :=
  1 + 2 * Real.eulerMascheroniConstant + 2 * Real.log 2 + 3 * Real.log Real.pi -
    4 * Real.log (Real.Gamma (1 / 4))

theorem main : sierpinskiS = proposedDelta - 1 := by
  sorry

end OMA.S_oeis_a241017
