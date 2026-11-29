import OMAStatements.S_mo_500735
import Mathlib

namespace OMA.P500735

open OMA.S_mo_500735

theorem main : ∀ (G : Type) [Group G] [Fintype G] (k : ℕ), 0 < k →
    (k ≤ chowlaSize G ↔ k ≤ (Finset.univ.filter (fun x : G => k < orderOf x)).card) := by
  classical
  intro G _ _ k hk
  unfold chowlaSize
  rw [Finset.le_sup_iff (show (⊥ : ℕ) < k from hk)]
  constructor
  · rintro ⟨s, _, h⟩
    split_ifs at h with hs
    · apply h.trans
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt h (hs.2 x hx)⟩
    · omega
  · intro h
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq h
    have hgood : Chowla s := ⟨Finset.card_pos.mp (hc ▸ hk), fun x hx => by
      rw [hc]
      exact (Finset.mem_filter.mp (hs hx)).2⟩
    exact ⟨s, Finset.mem_univ _, by simp [hgood, hc]⟩

end OMA.P500735

theorem OMA.solution : type_of% @OMA.S_mo_500735.main := OMA.P500735.main
