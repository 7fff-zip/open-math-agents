import Mathlib

/-!
# Peetre's interpolation inequality for positive operators

Source: https://mathoverflow.net/questions/489780

For a bounded positive operator on a complex Hilbert space, the inequality
holds with both constants equal to one. The powers are those from the
continuous functional calculus, and the comparison is in the operator order.
-/

namespace OMA.S_mo_489780

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (A : H →L[ℂ] H) (s t : ℝ),
      0 ≤ A → 0 ≤ s → s ≤ t → CFC.rpow A s ≤ CFC.rpow A t + 1 := by
  sorry

end OMA.S_mo_489780
