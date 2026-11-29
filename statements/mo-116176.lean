import Mathlib

/-!
# Groups all of whose normal subgroups are principal

Source: https://mathoverflow.net/questions/116176
Problem by M. Shahryari (MathOverflow; CC BY-SA 3.0).

A normal subgroup of `G` is principal if it is the normal closure of a single
element, and `G` is a principal group if every normal subgroup is principal.
The question asks for a classification of principal groups, at least in the
nilpotent case. For finite nilpotent groups the answer is: exactly the cyclic
groups.
-/

namespace OMA.S_mo_116176

/-- Every normal subgroup of `G` is the normal closure of a single element. -/
def IsPrincipalGroup (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → ∃ x : G, N = Subgroup.normalClosure {x}

/-- A finite nilpotent group is a principal group if and only if it is cyclic. -/
theorem main : ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G],
    IsPrincipalGroup G ↔ IsCyclic G := by
  sorry

end OMA.S_mo_116176
