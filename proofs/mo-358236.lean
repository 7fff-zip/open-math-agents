import OMAStatements.S_mo_358236

-- Disproof for MathOverflow 358236: X = ℕ ∪ {∞}, ℕ discrete and the only open set containing ∞ is X.
-- X is compact and T₀; every closed subset is locally connected (isolated points, and ∞ whose only
-- neighbourhood is the connected whole subspace); but the open set ℕ is not compact, so X is not Noetherian.

namespace OMA.P358236
open Topology Filter Set

/-- `ℕ` plus a point `none` whose only neighbourhood is the whole space (`ℕ` itself discrete). -/
abbrev X : Type := Option ℕ

instance topX : TopologicalSpace X where
  IsOpen U := U = univ ∨ (none : Option ℕ) ∉ U
  isOpen_univ := Or.inl rfl
  isOpen_inter s t hs ht := by
    rcases hs with rfl | hs
    · simpa using ht
    · exact Or.inr fun h => hs h.1
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, s = univ
    · obtain ⟨s, hs, rfl⟩ := h
      exact Or.inl (eq_univ_of_univ_subset (subset_sUnion_of_mem hs))
    · simp only [not_exists, not_and] at h
      exact Or.inr fun ⟨s, hs, hn⟩ => ((hS s hs).resolve_left (h s hs)) hn

theorem isOpen_X (U : Set X) : IsOpen U ↔ U = univ ∨ (none : Option ℕ) ∉ U := Iff.rfl

theorem isOpen_some (n : ℕ) : IsOpen ({some n} : Set X) := by
  rw [isOpen_X]; right; simp

theorem nhds_none_eq (U : Set X) (hU : U ∈ 𝓝 (none : Option ℕ)) : U = univ := by
  obtain ⟨t, htU, ht, hnt⟩ := mem_nhds_iff.1 hU
  rcases (isOpen_X t).1 ht with rfl | h
  · exact eq_univ_of_univ_subset htU
  · exact absurd hnt h

instance : T0Space X := by
  rw [t0Space_iff_exists_isOpen_xor_mem]
  intro x y hxy
  rcases x with _ | n
  · rcases y with _ | m
    · exact absurd rfl hxy
    · exact ⟨{some m}, isOpen_some m, by simp⟩
  · refine ⟨{some n}, isOpen_some n, ?_⟩
    have : y ≠ some n := fun h => hxy h.symm
    simp [this]

instance : CompactSpace X := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun f _ => ⟨(none : Option ℕ), mem_univ _, ?_⟩⟩
  intro U hU
  rw [nhds_none_eq U hU]
  exact univ_mem

/-- In a subspace containing `none`, an open set containing `none` is everything. -/
theorem sub_open_none (C : Set X) (h : (none : Option ℕ) ∈ C) (s : Set C) (hs : IsOpen s)
    (hn : (⟨none, h⟩ : C) ∈ s) : s = univ := by
  obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hs
  rcases (isOpen_X U).1 hU with rfl | hU'
  · rfl
  · exact absurd hn hU'

theorem closed_lc (C : Set X) : LocallyConnectedSpace C := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  rintro ⟨x, hx⟩ U hU
  rcases x with _ | n
  · -- the point `none`: its only neighbourhood is the whole subspace, which is connected
    obtain ⟨t, htU, ht, hxt⟩ := mem_nhds_iff.1 hU
    have htu := sub_open_none C hx t ht hxt
    have hpre : PreconnectedSpace C := by
      rw [preconnectedSpace_iff_clopen]
      intro s hs
      by_cases hn : (⟨none, hx⟩ : C) ∈ s
      · exact Or.inr (sub_open_none C hx s hs.isOpen hn)
      · left
        have := sub_open_none C hx sᶜ hs.isClosed.isOpen_compl hn
        simpa using this
    refine ⟨univ, by rw [← htu]; exact htU, isOpen_univ, mem_univ _,
      ⟨⟨⟨none, hx⟩, mem_univ _⟩, isPreconnected_univ⟩⟩
  · -- a point of `ℕ` is isolated
    refine ⟨{⟨some n, hx⟩}, ?_, ?_, rfl, isConnected_singleton⟩
    · rw [singleton_subset_iff]; exact mem_of_mem_nhds hU
    · have : ({⟨some n, hx⟩} : Set C) = Subtype.val ⁻¹' ({some n} : Set X) := by
        ext ⟨y, hy⟩; simp [Subtype.ext_iff]
      rw [this]
      exact (isOpen_some n).preimage continuous_subtype_val

theorem not_noetherian : ¬ TopologicalSpace.NoetherianSpace X := by
  intro hN
  have hc : IsCompact (range (some : ℕ → Option ℕ) : Set X) :=
    (TopologicalSpace.noetherianSpace_iff_isCompact.1 hN) _
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun n : ℕ => ({some n} : Set X))
    (fun n => isOpen_some n) (by
      rintro _ ⟨n, rfl⟩
      exact mem_iUnion.2 ⟨n, rfl⟩)
  obtain ⟨m, hm⟩ := t.exists_nat_subset_range
  have := ht ⟨m, rfl⟩
  simp only [mem_iUnion, mem_singleton_iff, Option.some.injEq] at this
  obtain ⟨i, hi, rfl⟩ := this
  have := hm hi
  simp at this

end OMA.P358236

open OMA.P358236 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358236.main) := by
  intro H
  exact not_noetherian (H X inferInstance inferInstance fun C _ => closed_lc C)
