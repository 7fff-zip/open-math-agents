import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R2
import Mathlib
open EuclideanGeometry
-- Step Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R2.H2.R1.H3.R2
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R1_H3_R2.H1 := by
  intro X Y B hB
  classical
  have hsub : B ⊆ (X ×ˢ Y).image (fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2]) := by
    intro L hL
    obtain ⟨x, hx, y, hy, he⟩ := hB L hL
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, he.symm⟩
  calc B.card ≤ ((X ×ˢ Y).image (fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2])).card :=
        Finset.card_le_card hsub
    _ ≤ (X ×ˢ Y).card := Finset.card_image_le
    _ = X.card * Y.card := Finset.card_product X Y
