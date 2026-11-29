import Mathlib

/-!
# Palfy's theorem for nilpotent groups?

Source: https://mathoverflow.net/questions/137501
Credit: @Aryan-Poonacha

For a primitive permutation action of degree at least two, the source
answer gives the exact order, and identifies the group as cyclic.
-/

namespace OMA.S_mo_137501

theorem main : ∀ (n : ℕ), 1 < n → ∀ G : Subgroup (Equiv.Perm (Fin n)),
    Group.IsNilpotent G → MulAction.IsPreprimitive G (Fin n) →
    n.Prime ∧ Nat.card G = n ∧ IsCyclic G := by
  sorry

end OMA.S_mo_137501
