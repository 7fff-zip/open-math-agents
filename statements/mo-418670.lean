import Mathlib

/-!
# A finite-order element outside conjugates of a maximal compact subgroup

Source: https://mathoverflow.net/questions/418670

The infinite dihedral group with the discrete topology is a zero-dimensional
Lie group. It has a reflection whose conjugates avoid a specified maximal
compact subgroup and avoid every connected subgroup, hence every torus.
-/

namespace OMA.S_mo_418670

theorem main :
    letI : TopologicalSpace (DihedralGroup 0) := ⊥
    ∃ (x : DihedralGroup 0) (K : Subgroup (DihedralGroup 0)),
      orderOf x = 2 ∧ IsCompact (K : Set (DihedralGroup 0)) ∧
      (∀ L : Subgroup (DihedralGroup 0), K ≤ L →
        IsCompact (L : Set (DihedralGroup 0)) → L = K) ∧
      (∀ g : DihedralGroup 0, g * x * g⁻¹ ∉ K) ∧
      (∀ (T : Subgroup (DihedralGroup 0)), IsConnected (T : Set (DihedralGroup 0)) →
        ∀ g : DihedralGroup 0, g * x * g⁻¹ ∉ T) := by
  sorry

end OMA.S_mo_418670
