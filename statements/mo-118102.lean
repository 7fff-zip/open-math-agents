import Mathlib

/-!
# Transfer-free proof that the power map is a homomorphism

Source: https://mathoverflow.net/questions/118102

For a central subgroup `C` of finite index `(G : C)` of a group `G`, the power map
`G → C, g ↦ g ^ (G : C)` is a group homomorphism. The question asks whether this well-known
fact (Robinson 10.1.3, Isaacs 5.6) has a proof that avoids the transfer map. The choice of
proof method cannot be expressed as a Lean statement, so what is formalized here is the
theorem the question is about: for every group `G` and every central subgroup `C` of finite
index, `g ^ (G : C)` lies in `C` for every `g`, and `(g * h) ^ (G : C) = g ^ (G : C) * h ^ (G : C)`
for all `g h`.

The comments note that the finite index of a central subgroup is essential: for the dihedral
group of order `8` and `n = 2`, every `g ^ 2` is central but `g ↦ g ^ 2` is not a homomorphism.
-/

namespace OMA.S_mo_118102

theorem main : ∀ (G : Type) [Group G] (C : Subgroup G), C ≤ Subgroup.center G → C.index ≠ 0 →
    ∀ g h : G, g ^ C.index ∈ C ∧ (g * h) ^ C.index = g ^ C.index * h ^ C.index := by
  sorry

end OMA.S_mo_118102
