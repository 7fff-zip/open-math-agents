import Mathlib

/-!
# Commuting pairs in finite nilpotent Lie rings

Source: https://mathoverflow.net/questions/228080
Credit: @jarrettbranch

For a finite group the number of commuting pairs divided by the order is an integer (the number of
conjugacy classes), and the same holds for finite nilpotent rings. The question's second part: *Is
there a finite nilpotent Lie algebra L such that the ratio c(L) = |{(x, y) ∈ L × L : [x, y] = 0}|/|L|
is not integer?*

Conventions:
* `L` is a finite nilpotent Lie ring (a Lie algebra over `ℤ`, covering Lie algebras over finite
  fields and finite rings).
* `main` states the negative answer: `|L|` divides the number of commuting pairs.
-/

namespace OMA.S_mo_228080

/-- The question of mo-228080 (part 2), in the negative. -/
theorem main : ∀ (L : Type) [LieRing L] [Finite L], LieRing.IsNilpotent L →
    Nat.card L ∣ Nat.card {xy : L × L // ⁅xy.1, xy.2⁆ = 0} := by
  sorry

end OMA.S_mo_228080
