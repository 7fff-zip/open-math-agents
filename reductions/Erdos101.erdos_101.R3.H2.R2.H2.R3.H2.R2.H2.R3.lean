import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2
import Mathlib

/-!
# Axis-parallel elimination for anchor-disjoint rich-line sparsity (`R3`)

Every finite planar set `T` determines at most `|T| / 4` vertical four-point lines and at most
`|T| / 4` horizontal four-point lines, since lines in a parallel class are pairwise disjoint on
`T`. Deleting both axis-parallel classes removes at most `|T| / 2` lines from any anchor-disjoint
family `A`, reducing `2 * s * |A| < |T|^2` (`7 ≤ s`) to the strictly oblique bound
`4 * s * |A'| < |T|^2` for sufficiently large `|T|`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Any finite planar set `T` has at most `|T| / 4` vertical and at most `|T| / 4` horizontal
four-point lines. -/
def H1 : Prop :=
  ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    4 * (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)).card ≤ T.card ∧
    4 * (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)).card ≤ T.card

/-- Anchor-disjoint quadratic rich-line sparsity restricted to strictly oblique lines (`7 ≤ s`). -/
def H2 : Prop :=
  ∀ s C : ℕ, 7 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
      4 * s * A.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2.H2 := by
  intro haxis hcore s C hs
  obtain ⟨N₀, hN₀⟩ := hcore s C hs
  refine ⟨max N₀ (2 * s + 1), fun T B hT hnc hBT hB hgen hdel A hA => ?_⟩
  obtain ⟨hv, hh⟩ := haxis T A (fun L hL => (hA L hL).1)
  let Av := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Ah := A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let Ao := A.filter (fun L => ∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1)
  have hsub : A ⊆ Av ∪ Ah ∪ Ao := by
    intro L hL
    by_cases h0 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, h0⟩))
    · by_cases h1 : ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, h1⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, ?_⟩)
        intro p hp q hq hpL hqL hpq
        exact ⟨fun e0 => h0 ⟨p, hp, q, hq, hpL, hqL, hpq, e0⟩,
          fun e1 => h1 ⟨p, hp, q, hq, hpL, hqL, hpq, e1⟩⟩
  have hcard : A.card ≤ Av.card + Ah.card + Ao.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le (Av ∪ Ah) Ao).trans (Nat.add_le_add_right (Finset.card_union_le Av Ah) _))
  have hAo : 4 * s * Ao.card < T.card ^ 2 := by
    refine hN₀ T B ((le_max_left N₀ _).trans hT) hnc hBT hB hgen hdel Ao ?_
    intro L hL
    obtain ⟨hLA, hobl⟩ := Finset.mem_filter.mp hL
    exact ⟨(hA L hLA).1, (hA L hLA).2, hobl⟩
  have hTbig : 2 * s + 1 ≤ T.card := (le_max_right N₀ _).trans hT
  have h2s : 2 * s * T.card < T.card ^ 2 := by nlinarith
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3
