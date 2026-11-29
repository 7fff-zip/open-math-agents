import OMAStatements.S_mo_259740
import Mathlib

open OMA.S_mo_259740

private def coverBlock {X : Type*} (s : Set X) (hs : s.Nonempty) : Covering X where
  blocks := {t | t = s ∨ ∃ x ∉ s, t = {x}}
  nonempty_block t ht := by
    rcases ht with rfl | ⟨x, _, rfl⟩
    · exact hs
    · exact ⟨x, rfl⟩
  covers x := by
    classical
    by_cases hx : x ∈ s
    · exact ⟨s, Or.inl rfl, hx⟩
    · exact ⟨{x}, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  incomparable t ht u hu h := by
    rcases ht with rfl | ⟨x, hx, rfl⟩
    · rcases hu with rfl | ⟨y, hy, rfl⟩
      · rfl
      · obtain ⟨z, hz⟩ := hs
        have hzy : z = y := h hz
        exact (hy (hzy ▸ hz)).elim
    · rcases hu with rfl | ⟨y, hy, rfl⟩
      · exact (hx (Set.singleton_subset_iff.mp h)).elim
      · exact congrArg (fun z => ({z} : Set X)) (Set.singleton_subset_singleton.mp h)

private def omitFromBlock {X : Type*} (s : Set X) {x y : X}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : Covering X where
  blocks := {t | ∃ z ∈ s, t = ({z} : Set X)ᶜ}
  nonempty_block t ht := by
    classical
    obtain ⟨z, hz, rfl⟩ := ht
    by_cases h : x = z
    · exact ⟨y, fun hyz => hxy (h.trans hyz.symm)⟩
    · exact ⟨x, h⟩
  covers z := by
    classical
    by_cases h : z = x
    · exact ⟨({y} : Set X)ᶜ, ⟨y, hy, rfl⟩, fun hzy => hxy (h.symm.trans hzy)⟩
    · exact ⟨({x} : Set X)ᶜ, ⟨x, hx, rfl⟩, h⟩
  incomparable t ht u hu h := by
    classical
    obtain ⟨a, _, rfl⟩ := ht
    obtain ⟨b, _, rfl⟩ := hu
    by_contra h'
    have hab : b ≠ a := fun hab => h' (by rw [hab])
    exact h hab (by rfl)

private theorem separateRefinement {X : Type*} (A B : Covering X) (hAB : ¬ A ≤ B) :
    let _ : TopologicalSpace (Covering X) := intervalTopology X
    ∃ U V : Set (Covering X), IsOpen U ∧ IsOpen V ∧ A ∈ U ∧ B ∈ V ∧ Disjoint U V := by
  classical
  change ¬ ∀ s ∈ A.blocks, ∃ t ∈ B.blocks, s ⊆ t at hAB
  push Not at hAB
  obtain ⟨s, hs, hmiss⟩ := hAB
  obtain ⟨x, hx⟩ := A.nonempty_block s hs
  obtain ⟨t, ht, hxt⟩ := B.covers x
  obtain ⟨y, hy, hyt⟩ := Set.not_subset.mp (hmiss t ht)
  have hxy : x ≠ y := fun h => hyt (h ▸ hxt)
  let D := omitFromBlock s hx hy hxy
  let E := coverBlock s ⟨x, hx⟩
  refine ⟨{C | ¬ C ≤ D}, {C | ¬ E ≤ C}, ?_, ?_, ?_, ?_, ?_⟩
  · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨D, rfl⟩)
  · exact TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨E, rfl⟩)
  · intro h
    obtain ⟨u, hu, hsu⟩ := h s hs
    obtain ⟨z, hz, rfl⟩ := hu
    exact hsu hz (by rfl)
  · intro h
    obtain ⟨u, hu, hsu⟩ := h s (Or.inl rfl)
    exact hmiss u hu hsu
  · apply Set.disjoint_left.mpr
    intro C hCD hEC
    apply hCD
    intro v hv
    have hnot : ¬ s ⊆ v := by
      intro hsv
      apply hEC
      intro w hw
      rcases hw with rfl | ⟨z, _, rfl⟩
      · exact ⟨v, hv, hsv⟩
      · obtain ⟨u, hu, hzu⟩ := C.covers z
        exact ⟨u, hu, Set.singleton_subset_iff.mpr hzu⟩
    obtain ⟨z, hz, hzv⟩ := Set.not_subset.mp hnot
    refine ⟨({z} : Set X)ᶜ, ⟨z, hz, rfl⟩, ?_⟩
    intro w hw hwz
    exact hzv (hwz ▸ hw)

theorem OMA.solution : type_of% @OMA.S_mo_259740.main := by
  intro X _
  let _ : TopologicalSpace (Covering X) := intervalTopology X
  apply (t2Space_iff (Covering X)).mpr
  intro A B h
  classical
  by_cases hAB : A ≤ B
  · obtain ⟨U, V, hU, hV, hBU, hAV, hd⟩ :=
      separateRefinement B A (fun hBA => h (le_antisymm hAB hBA))
    exact ⟨V, U, hV, hU, hAV, hBU, hd.symm⟩
  · exact separateRefinement A B hAB
