import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2
import Mathlib

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2.H1 := by
  intro U L hL
  have hfour : ∀ l ∈ L, (U.filter (fun p => p ∈ l)).card = 4 := fun l hl => by
    simpa [← Set.ncard_coe_finset, Finset.coe_filter, Set.inter_def, and_comm] using (hL l hl).2
  constructor
  · calc
      ∑ p ∈ U, (L.filter (p ∈ ·)).card
          = ∑ p ∈ U, ∑ l ∈ L, (if p ∈ l then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.card_filter]
      _ = ∑ l ∈ L, ∑ p ∈ U, (if p ∈ l then 1 else 0) := Finset.sum_comm
      _ = ∑ l ∈ L, (U.filter (fun p => p ∈ l)).card := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _l ∈ L, 4 := Finset.sum_congr rfl hfour
      _ = 4 * L.card := by simp [Nat.mul_comm]
  · let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun l => (U.filter (fun p => p ∈ l)).offDiag
    have hcard : ∀ l ∈ L, (P l).card = 12 := fun l hl => by
      simp only [P, Finset.offDiag_card, hfour l hl]
    have hdisj : (L : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
      intro l hl l' hl' hne
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨p, q⟩ h1 h2
      simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
      obtain ⟨⟨_, hpl⟩, ⟨_, hql⟩, hpq⟩ := h1
      obtain ⟨⟨_, hpl'⟩, ⟨_, hql'⟩, _⟩ := h2
      apply hne
      obtain ⟨⟨x, _, y, _, _, rfl⟩, _⟩ := hL l hl
      obtain ⟨⟨x', _, y', _, _, rfl⟩, _⟩ := hL l' hl'
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hpq).symm.trans
        (affineSpan_pair_eq_of_mem_of_mem_of_ne hpl' hql' hpq)
    have hsub : L.biUnion P ⊆ U.offDiag := by
      intro x hx
      simp only [Finset.mem_biUnion, P, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
      obtain ⟨l, _, ⟨hp, _⟩, ⟨hq, _⟩, hne⟩ := hx
      exact ⟨hp, hq, hne⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      Finset.offDiag_card] at h1
    have h2 : U.card * U.card - U.card = U.card * (U.card - 1) := by rw [Nat.mul_sub_one]
    omega
