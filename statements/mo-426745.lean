import Mathlib

/-!
# A sharp length obstruction for broadcast selection by bit tests

Selecting the complement of each single object forces one private coordinate per object when there are at least three objects. Thus sublinear code length is impossible even with unrestricted broadcast length. The coordinate-per-object code attains the length bound.

Source: https://mathoverflow.net/questions/426745
Credit: @marcusbuffett
-/

namespace OMA.S_mo_426745

/-- A broadcast specifies values on a chosen set of coordinates. -/
def universal {n m : ℕ} (code : Fin n → Fin m → Bool) : Prop :=
  ∀ S : Set (Fin n), ∃ (J : Set (Fin m)) (value : Fin m → Bool),
    ∀ i, i ∈ S ↔ ∀ k ∈ J, code i k = value k

theorem main : ∀ n m : ℕ, 3 ≤ n →
    ((∃ code : Fin n → Fin m → Bool, universal code) ↔ n ≤ m) := by sorry

end OMA.S_mo_426745
