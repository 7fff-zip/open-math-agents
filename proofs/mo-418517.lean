import OMAStatements.S_mo_418517
import Mathlib

open OMA.S_mo_418517

private theorem spec {α β : Type*} [LinearOrder β] (S : Finset α) (f : α → β) (x : α) :
    x ∈ best S f ↔ x ∈ S ∧ ∀ y ∈ S, f y ≤ f x := by
  classical
  by_cases h : S.Nonempty
  · simp only [best, dif_pos h, Finset.mem_filter]
    constructor
    · rintro ⟨hx,he⟩
      refine ⟨hx,fun y hy => ?_⟩
      rw [he]
      exact Finset.le_max' _ _ (Finset.mem_image_of_mem f hy)
    · rintro ⟨hx,upper⟩
      refine ⟨hx, le_antisymm (Finset.le_max' _ _ (Finset.mem_image_of_mem f hx)) ?_⟩
      apply Finset.max'_le
      intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      exact upper y hy
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, best]

private theorem existsBest {α β : Type*} [LinearOrder β] (S : Finset α) (f : α → β) :
    (best S f).Nonempty ↔ S.Nonempty := by
  classical
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x, ((spec ..).mp hx).1⟩
  · intro h
    obtain ⟨x,hx,hm⟩ := Finset.mem_image.mp ((S.image f).max'_mem (h.image f))
    refine ⟨x,(spec ..).mpr ⟨hx,fun y hy => ?_⟩⟩
    rw [hm]
    exact Finset.le_max' _ _ (Finset.mem_image_of_mem f hy)

theorem OMA.solution : type_of% @OMA.S_mo_418517.main := by
  intro n E s t μ C P hμ _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A
    simp [spec, and_assoc]
  · apply (existsBest ..).mpr
    exact ⟨∅, by simp⟩
  · intro A
    simp [spec, and_assoc]
  · rw [existsBest]
    simp [Finset.Nonempty]
  · intro A B hab
    unfold reliability
    apply Finset.sum_le_sum
    intro F hf
    have mono := @SimpleGraph.fromEdgeSet_mono (Fin n) (↑(A ∩ F)) (↑(B ∩ F))
      (Finset.inter_subset_inter hab (Finset.Subset.refl _))
    split_ifs with ha hb hb
    · rfl
    · exact (hb (ha.mono mono)).elim
    · exact hμ F hf
    · rfl
  · intro p hp
    constructor
    · intro F hf
      have hs := Finset.mem_powerset.mp hf
      apply mul_nonneg
      · exact Finset.prod_nonneg fun e he => (hp e (hs he)).1
      · exact Finset.prod_nonneg fun e he => sub_nonneg.mpr (hp e (Finset.mem_sdiff.mp he).1).2
    · unfold productLaw
      rw [← Finset.prod_add]
      simp
