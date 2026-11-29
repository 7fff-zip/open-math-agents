import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1

/-!
Each surviving line meets V0 and V1 once, and the two points differ in both
coordinates, so the slope is positive or negative. A large subfamily of one sign
inherits the cross-ratio bound.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R1

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

private theorem half_ge {ρ n : ℝ} {a b c : ℕ}
    (hsum : c ≤ a + b) (hle : ρ * n ≤ (c : ℝ)) :
    ρ / 2 * n ≤ (a : ℝ) ∨ ρ / 2 * n ≤ (b : ℝ) := by
  by_contra h
  push_neg at h
  have : (c : ℝ) ≤ (a : ℝ) + (b : ℝ) := by exact_mod_cast hsum
  linarith

def H1 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L →
          0 < (y 0 - x 0) * (y 1 - x 1)) →
        ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3)

def H2 : Prop :=
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ ρ : ℝ, 0 < ρ → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S → V1 ⊆ S → V2 ⊆ S → V3 ⊆ S →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ρ * (S.card : ℝ) ≤ V0.card → ρ * (S.card : ℝ) ≤ V1.card →
      ρ * (S.card : ℝ) ≤ V2.card → ρ * (S.card : ℝ) ≤ V3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²), ρ * (S.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ L ∈ A', ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L →
          (y 0 - x 0) * (y 1 - x 1) < 0) →
        ∃ B ⊆ A', η * (S.card : ℝ) ^ 2 ≤ B.card ∧
          ∃ K : Finset ℝˣ, K.card ≤ k ∧
            ∀ L1 ∈ B, ∀ L2 ∈ B, ∀ L3 ∈ B,
              ∀ x ∈ V0, ∀ y ∈ V1, ∀ z ∈ V2, ∀ w1 ∈ V2, ∀ w2 ∈ V1, ∀ w3 ∈ V0,
                x ∈ L1 → y ∈ L1 → w1 ∈ L1 →
                x ∈ L2 → w2 ∈ L2 → z ∈ L2 →
                w3 ∈ L3 → y ∈ L3 → z ∈ L3 →
                ∀ t1 t2 t3 : ℝ,
                  w1 = (1 - t1) • x + t1 • y →
                  z = (1 - t2) • x + t2 • w2 →
                  z = (1 - t3) • w3 + t3 • y →
                  ∃ u ∈ K, (u : ℝ) = (1 - t2) * (t1 / (1 - t1)) / t3)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1.H3 := by
  intro hPos hNeg hVert hHoriz ρ hρ
  obtain ⟨k1, η1, hη1, N1, hN1⟩ := hPos hVert hHoriz (ρ / 2) (by linarith)
  obtain ⟨k2, η2, hη2, N2, hN2⟩ := hNeg hVert hHoriz (ρ / 2) (by linarith)
  refine ⟨max k1 k2, min η1 η2, lt_min hη1 hη2, max N1 N2, ?_⟩
  intro S hN hcol V0 V1 V2 V3 hV0S hV1S hV2S hV3S hd01 hd02 hd03 hd12 hd13 hd23
    hV0 hV1 hV2 hV3 A' hAcard hArain haxis
  let Apos := A'.filter (fun L => ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L →
    0 < (y 0 - x 0) * (y 1 - x 1))
  let Aneg := A'.filter (fun L => ∀ x ∈ V0, ∀ y ∈ V1, x ∈ L → y ∈ L →
    (y 0 - x 0) * (y 1 - x 1) < 0)
  have hcover : A' ⊆ Apos ∪ Aneg := by
    intro L hL
    have hV0c : (V0.filter (fun p => p ∈ L)).card = 1 := (hArain L hL).2.1
    have hV1c : (V1.filter (fun p => p ∈ L)).card = 1 := (hArain L hL).2.2.1
    obtain ⟨x, hx⟩ := card_eq_one.mp hV0c
    obtain ⟨y, hy⟩ := card_eq_one.mp hV1c
    have hxmem : x ∈ V0.filter (fun p => p ∈ L) := by simp [hx]
    have hymem : y ∈ V1.filter (fun p => p ∈ L) := by simp [hy]
    have hxV : x ∈ V0 := (mem_filter.mp hxmem).1
    have hxL : x ∈ L := (mem_filter.mp hxmem).2
    have hyV : y ∈ V1 := (mem_filter.mp hymem).1
    have hyL : y ∈ L := (mem_filter.mp hymem).2
    have hxy : x ≠ y := (disjoint_iff_ne.mp hd01) x hxV y hyV
    have hcoord := haxis L hL x (hV0S hxV) y (hV1S hyV) hxL hyL hxy
    have hne : (y 0 - x 0) * (y 1 - x 1) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hcoord.1.symm) (sub_ne_zero.mpr hcoord.2.symm)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply mem_union_right
      refine mem_filter.mpr ⟨hL, ?_⟩
      intro x' hx' y' hy' hx'L hy'L
      have hx'eq : x' = x := by
        have : x' ∈ V0.filter (fun p => p ∈ L) := mem_filter.mpr ⟨hx', hx'L⟩
        simpa [hx] using this
      have hy'eq : y' = y := by
        have : y' ∈ V1.filter (fun p => p ∈ L) := mem_filter.mpr ⟨hy', hy'L⟩
        simpa [hy] using this
      simpa [hx'eq, hy'eq] using hlt
    · apply mem_union_left
      refine mem_filter.mpr ⟨hL, ?_⟩
      intro x' hx' y' hy' hx'L hy'L
      have hx'eq : x' = x := by
        have : x' ∈ V0.filter (fun p => p ∈ L) := mem_filter.mpr ⟨hx', hx'L⟩
        simpa [hx] using this
      have hy'eq : y' = y := by
        have : y' ∈ V1.filter (fun p => p ∈ L) := mem_filter.mpr ⟨hy', hy'L⟩
        simpa [hy] using this
      simpa [hx'eq, hy'eq] using hgt
  have hsum : A'.card ≤ Apos.card + Aneg.card :=
    (card_le_card hcover).trans (card_union_le _ _)
  have hhalf := half_ge hsum hAcard
  have hV0' : ρ / 2 * (S.card : ℝ) ≤ V0.card := by nlinarith
  have hV1' : ρ / 2 * (S.card : ℝ) ≤ V1.card := by nlinarith
  have hV2' : ρ / 2 * (S.card : ℝ) ≤ V2.card := by nlinarith
  have hV3' : ρ / 2 * (S.card : ℝ) ≤ V3.card := by nlinarith
  rcases hhalf with hpos | hneg
  · obtain ⟨B, hBsub, hBcard, K, hKcard, hK⟩ := hN1 S ((le_max_left N1 N2).trans hN) hcol
      V0 V1 V2 V3 hV0S hV1S hV2S hV3S hd01 hd02 hd03 hd12 hd13 hd23
      hV0' hV1' hV2' hV3' Apos hpos
      (fun L hL => hArain L (mem_filter.mp hL).1)
      (fun L hL => haxis L (mem_filter.mp hL).1)
      (fun L hL => (mem_filter.mp hL).2)
    refine ⟨B, hBsub.trans (filter_subset _ A'), ?_, K, hKcard.trans (Nat.le_max_left k1 k2), hK⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left η1 η2) (sq_nonneg _)).trans hBcard
  · obtain ⟨B, hBsub, hBcard, K, hKcard, hK⟩ := hN2 S ((le_max_right N1 N2).trans hN) hcol
      V0 V1 V2 V3 hV0S hV1S hV2S hV3S hd01 hd02 hd03 hd12 hd13 hd23
      hV0' hV1' hV2' hV3' Aneg hneg
      (fun L hL => hArain L (mem_filter.mp hL).1)
      (fun L hL => haxis L (mem_filter.mp hL).1)
      (fun L hL => (mem_filter.mp hL).2)
    refine ⟨B, hBsub.trans (filter_subset _ A'), ?_, K, hKcard.trans (Nat.le_max_right k1 k2), hK⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_right η1 η2) (sq_nonneg _)).trans hBcard

end OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R3_H2_R1_H3_R1_H3_R1
