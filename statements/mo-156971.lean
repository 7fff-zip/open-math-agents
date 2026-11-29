import Mathlib

/-!
# Increasing tower of subsets of ${1, ..., k}$

Source: https://mathoverflow.net/questions/156971
Credit: @Aryan-Poonacha

-/

namespace OMA.S_mo_156971

/-- Every step adds a point absent from all previous sets. The injective family
in main enumerates the members of the set X in the source. -/
def hasTower {n k : ℕ} (X : Fin n → Finset (Fin k)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i, ∃ a ∈ X (e i), ∀ j < i, a ∉ X (e j)

def incidence {k : ℕ} (s : Finset (Fin k)) (a : Fin k) : ZMod 2 :=
  if a ∈ s then 1 else 0

theorem main : ∀ (k n : ℕ) (X : Fin n → Finset (Fin k)), Function.Injective X →
    (hasTower X ↔ LinearIndependent (ZMod 2) (fun i => incidence (X i))) := by
  sorry

end OMA.S_mo_156971
