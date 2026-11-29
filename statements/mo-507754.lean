import Mathlib

namespace OMA.S_mo_507754

theorem main : ∀ (F : Type*) [Field F] (G : Subgroup Fˣ) [Fintype G],
    ∃ t : G, orderOf t = Fintype.card G ∧
      ∀ i : ℕ, (∑ g : G, (g.val.val : F) ^ i) =
        if Fintype.card G ∣ i then (Fintype.card G : F) else 0 := by
  sorry

end OMA.S_mo_507754
