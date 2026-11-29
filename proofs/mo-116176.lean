import OMAStatements.S_mo_116176

namespace MO116176Proof

open OMA.S_mo_116176

theorem principal_iff (G : Type) [Group G] [Finite G] [Group.IsNilpotent G] :
    IsPrincipalGroup G ↔ IsCyclic G := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h ⊤ (Subgroup.normal_top)
    by_contra hcyc
    have hne : Subgroup.zpowers x ≠ ⊤ := by
      intro htop
      exact hcyc ⟨x, fun y => by
        have : y ∈ Subgroup.zpowers x := htop ▸ Subgroup.mem_top y
        exact Subgroup.mem_zpowers_iff.mp this⟩
    obtain ⟨M, hM, hxM⟩ := (eq_top_or_exists_le_coatom (Subgroup.zpowers x)).resolve_left hne
    have hMnorm : M.Normal := by
      have hlt : M < Subgroup.normalizer (M : Set G) :=
        Group.normalizerCondition_of_isNilpotent M (lt_top_iff_ne_top.mpr hM.1)
      have : Subgroup.normalizer (M : Set G) = ⊤ := hM.2 _ hlt
      exact Subgroup.normalizer_eq_top_iff.mp this
    have hle : Subgroup.normalClosure {x} ≤ M :=
      Subgroup.normalClosure_le_normal (by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact hxM (Subgroup.mem_zpowers x))
    exact hM.1 (top_le_iff.mp (hx ▸ hle))
  · intro hcyc N hN
    obtain ⟨g, hg⟩ := (inferInstance : IsCyclic N).exists_generator
    refine ⟨(g : G), le_antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg ⟨y, hy⟩)
      have : y = (g : G) ^ k := by
        have := congrArg Subtype.val hk
        simpa using this.symm
      rw [this]
      exact Subgroup.zpow_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton _)) k
    · exact Subgroup.normalClosure_le_normal (by
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact g.2)

end MO116176Proof

theorem OMA.solution : type_of% @OMA.S_mo_116176.main := by
  intro G _ _ _
  exact MO116176Proof.principal_iff G
