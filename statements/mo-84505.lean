import Mathlib

/-! MathOverflow 84505. A sufficient condition is strict negativity of all
entries and restrictions only on two-by-two minors. Swapping the two columns
encodes either sign of a determinant. One-by-one signs are fixed already. -/
namespace OMA.S_mo_84505

def region {n k : ℕ} (a b c d : Fin k → Fin n) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | (∀ i j, A i j < 0) ∧ ∀ s,
    A (a s) (c s) * A (b s) (d s) < A (a s) (d s) * A (b s) (c s)}

theorem main : ∀ (n k : ℕ) (a b c d : Fin k → Fin n),
    (region a b c d).Nonempty → IsPathConnected (region a b c d) := by sorry

end OMA.S_mo_84505
