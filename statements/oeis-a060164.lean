import Mathlib

/-!
# A060164: Number of orbits of length n under the map whose periodic points are counted by A000364.

Source: https://oeis.org/A060164
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a060164

open Function

-- In A060164 the 61 points of period 3 are the fixed points of the third
-- iterate, including the single fixed point of the original map.
theorem main : ∀ {X : Type*} (f : X → X),
    (fixedPoints f).ncard = 1 → (ptsOfPeriod f 3).ncard = 61 →
    (periodicOrbit f '' {x | minimalPeriod f x = 3}).ncard = 20 := by
  sorry

end OMA.S_oeis_a060164
