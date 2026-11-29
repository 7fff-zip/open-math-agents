import Mathlib

/-!
# MathOverflow 292721: Union of the conjugates of maximal subgroups

Source: https://mathoverflow.net/questions/292721
Credit: Sudharsan Rajendiran

Let `[H, G]` be an interval in the subgroup lattice of a finite group `G` with `H ≠ G` such that
(1) there is `x ∈ G` with `⟨H, x⟩ = G`, and (2) `K g H = H g K` for every `K ∈ [H, G]` and `g ∈ G`.
The question asks whether the union of the conjugates of the coatoms of `[H, G]` (the maximal
subgroups of `G` containing `H`) is a proper subset of `G`, equivalently whether there is `x ∈ G` with
`⟨H, g x g⁻¹⟩ = G` for all `g ∈ G`; GAP checks support a positive answer. We state the positive answer
in the second (equivalent) form.

Conventions: `⟨H, y⟩` is `H ⊔ Subgroup.zpowers y`; `K g H` is the pointwise set product
`K * {g} * H`.
-/

namespace OMA.S_mo_292721

open scoped Pointwise in
/-- Condition (2): `K g H = H g K` for all intermediate subgroups `K` and all `g`. -/
def DoubleCosetCond {G : Type} [Group G] (H : Subgroup G) : Prop :=
  ∀ K : Subgroup G, H ≤ K → ∀ g : G,
    (K : Set G) * {g} * (H : Set G) = (H : Set G) * {g} * (K : Set G)

theorem main :
    ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ →
      (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → DoubleCosetCond H →
        ∃ x : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤ := by
  sorry

end OMA.S_mo_292721
