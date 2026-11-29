import Mathlib

namespace OMA.S_mo_474161

abbrev Permutation := Equiv.Perm (Fin 5)

-- Source https://mathoverflow.net/questions/474161.
-- A subpermutation selects occurrences with multiplicity and allows any order.
theorem main : ∀ a : List Permutation, a.length = 9 →
    (∀ g ∈ a, Equiv.Perm.sign g = -1) →
    ∃ b : List Permutation, b ≠ [] ∧ b.Subperm a ∧ b.prod = 1 := by sorry

end OMA.S_mo_474161
