import Mathlib

/-!
# Perfect DTI-groups

Source: https://mathoverflow.net/questions/360058
Credit: @jarrettbranch

A subgroup `H` of `G` is a TI-subgroup if `H ∩ H^g ∈ {1, H}` for every `g ∈ G`; `G` is a DTI-group if
the derived subgroups of all its subgroups are TI-subgroups. The question: *Is it true that a
non-trivial finite perfect DTI-group is necessarily simple?*

Conventions:
* For `K ≤ G`, its derived subgroup is `commutator K` mapped into `G`. The conjugate `H^g` is the
  image of `H` under conjugation by `g`.
* Perfect means `commutator G = ⊤`; non-trivial means `Nontrivial G`; simple is `IsSimpleGroup G`.
* `main` states the affirmative answer.
-/

namespace OMA.S_mo_360058

/-- `H` is a TI-subgroup of `G`. -/
def IsTI {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ g : G, H ⊓ H.map (MulAut.conj g).toMonoidHom = ⊥ ∨ H ⊓ H.map (MulAut.conj g).toMonoidHom = H

/-- `G` is a DTI-group. -/
def IsDTI (G : Type) [Group G] : Prop :=
  ∀ K : Subgroup G, IsTI ((commutator K).map K.subtype)

/-- The question of mo-360058, in the affirmative. -/
theorem main : ∀ (G : Type) [Group G] [Finite G], Nontrivial G → commutator G = ⊤ →
    IsDTI G → IsSimpleGroup G := by
  sorry

end OMA.S_mo_360058
