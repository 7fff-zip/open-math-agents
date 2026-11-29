import Mathlib

/-!
# Maximal factorizations of finite simple groups

Source: https://mathoverflow.net/questions/509580
Credit: Sudharsan Rajendiran

Let `G` be a finite simple group and `M_1, M_2, M_3, M_4` four distinct, non-conjugate maximal
subgroups of `G` with `M_1 M_2 = G = M_3 M_4`. The asker conjectures that there are
`i ∈ {1, 2}` and `j ∈ {3, 4}` with `M_i M_j = G`, and reports checking it for all simple groups of
order less than `600000`.

Conventions: maximal subgroup means `IsCoatom` in the subgroup lattice; simple means
`IsSimpleGroup`. The four subgroups are read as pairwise non-conjugate (which implies distinct),
where `N` is conjugate to `M` if `N = g M g⁻¹` for some `g`. The product `M N = G` means every element
of `G` is `m * n` with `m ∈ M`, `n ∈ N`. The four subgroups are `M 0, M 1, M 2, M 3`
(for `M_1, ..., M_4`).
-/

namespace OMA.S_mo_509580

/-- `N` is conjugate to `M`: `N = g M g⁻¹` for some `g ∈ G`. -/
def IsConj' {G : Type} [Group G] (M N : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M

/-- The product set `M N` is the whole group: every element is `m * n`, `m ∈ M`, `n ∈ N`. -/
def Factorizes {G : Type} [Group G] (M N : Subgroup G) : Prop :=
  ∀ g : G, ∃ m ∈ M, ∃ n ∈ N, g = m * n

theorem main :
    ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
      ∀ M : Fin 4 → Subgroup G, (∀ i, IsCoatom (M i)) →
        (∀ i j, i ≠ j → ¬ IsConj' (M i) (M j)) →
        Factorizes (M 0) (M 1) → Factorizes (M 2) (M 3) →
        ∃ i ∈ ({0, 1} : Finset (Fin 4)), ∃ j ∈ ({2, 3} : Finset (Fin 4)),
          Factorizes (M i) (M j) := by
  sorry

end OMA.S_mo_509580
