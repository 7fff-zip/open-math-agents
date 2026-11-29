import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2.H2 := by
  intro η hη S V2 V3 hV2 hV3 p₀ hp₀ hp2 _ hd23 E hE hEcard hrich
  have c4 {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
      (S.filter (· ∈ L)).card = 4 := by
    rw [← Set.ncard_coe_finset, show ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S
      by ext; simp [and_comm]]
    exact h.2
  have hA : E.card ≤ (3 * S.card) * (E.image (fun yz => line[ℝ, p₀, yz.1])).card := by
    refine card_le_mul_card_image E _ fun L hL => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hL
    have hsub : E.filter (fun x => line[ℝ, p₀, x.1] = line[ℝ, p₀, w.1]) ⊆
        ((S.filter (· ∈ line[ℝ, p₀, w.1])).erase p₀) ×ˢ V3 := fun x hx => by
      obtain ⟨hxE, hxL⟩ := mem_filter.mp hx
      obtain ⟨h1, h2⟩ := mem_product.mp (hE hxE)
      exact mem_product.mpr ⟨mem_erase.mpr ⟨fun h => hp2 (h ▸ h1),
        mem_filter.mpr ⟨hV2 h1, hxL ▸ right_mem_affineSpan_pair ℝ _ _⟩⟩, h2⟩
    calc _ ≤ _ := card_le_card hsub
      _ = 3 * V3.card := by
          rw [card_product, card_erase_of_mem (mem_filter.mpr ⟨hp₀, left_mem_affineSpan_pair ℝ _ _⟩),
            c4 (hrich w hw).2.1]
      _ ≤ 3 * S.card := Nat.mul_le_mul_left 3 (card_le_card hV3)
  have hB : E.card ≤ 12 * (E.image (fun yz => line[ℝ, yz.1, yz.2])).card := by
    refine card_le_mul_card_image E _ fun L hL => ?_
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hL
    have hsub : E.filter (fun x => line[ℝ, x.1, x.2] = line[ℝ, w.1, w.2]) ⊆
        (S.filter (· ∈ line[ℝ, w.1, w.2])).offDiag := fun x hx => by
      obtain ⟨hxE, hxL⟩ := mem_filter.mp hx
      obtain ⟨h1, h2⟩ := mem_product.mp (hE hxE)
      exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨hV2 h1, hxL ▸ left_mem_affineSpan_pair ℝ _ _⟩,
        mem_filter.mpr ⟨hV3 h2, hxL ▸ right_mem_affineSpan_pair ℝ _ _⟩,
        fun h => disjoint_left.mp hd23 h1 (h ▸ h2)⟩
    exact (card_le_card hsub).trans_eq (by rw [offDiag_card, c4 (hrich w hw).2.2.2])
  have hAr : (E.card : ℝ) ≤ 3 * (S.card : ℝ) * (E.image (fun yz => line[ℝ, p₀, yz.1])).card := by
    exact_mod_cast hA
  have hBr : (E.card : ℝ) ≤ 12 * ((E.image (fun yz => line[ℝ, yz.1, yz.2])).card : ℝ) := by
    exact_mod_cast hB
  refine ⟨?_, by linarith⟩
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) S.card) with h0 | hpos
  · rw [← h0]; simp
  · linarith [le_of_mul_le_mul_left (by nlinarith :
      (S.card : ℝ) * (η * S.card) ≤ S.card * (3 * (E.image (fun yz => line[ℝ, p₀, yz.1])).card)) hpos]
