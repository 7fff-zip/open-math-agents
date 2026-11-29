import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3
import Mathlib

/-!
# Axis-parallel line elimination for four-point line cores (`R3`)

In any finite planar configuration `U` with a family `L` of four-point lines in `U`:
1. Distinct vertical four-point lines are pairwise disjoint on `U`, so at most `|U| / 4` lines of
   `L` are vertical, and every point `p ∈ U` lies on at most one vertical line of `L`.
2. Distinct horizontal four-point lines are pairwise disjoint on `U`, so at most `|U| / 4` lines
   of `L` are horizontal, and every point `p ∈ U` lies on at most one horizontal line of `L`.

Deleting all vertical and horizontal lines from a dense, linear-minimum-degree core `(U, L)`
preserves both quadratic line density and linear minimum degree up to a factor of `2`, reducing
`Erdos101.R3.H2.R2.H2.R3.H2.R3.H2` to strictly oblique four-point line cores.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- Global and local bounds on vertical and horizontal four-point lines in a finite planar set. -/
def H1 : Prop :=
  ∀ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
    (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    4 * (L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧ p 0 = q 0)).card ≤ U.card ∧
    4 * (L.filter (fun l => ∃ p ∈ U, ∃ q ∈ U, p ∈ l ∧ q ∈ l ∧ p ≠ q ∧ p 1 = q 1)).card ≤ U.card ∧
    (∀ p ∈ U,
      (L.filter (fun l => p ∈ l ∧ ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0)).card ≤ 1 ∧
      (L.filter (fun l => p ∈ l ∧ ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1)).card ≤ 1)

/-- Anchor-disjoint core impossibility restricted to strictly oblique (neither vertical nor
horizontal) four-point lines. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 8 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ (∀ b ∈ B, b ∉ l) ∧
        (∀ a ∈ U, ∀ b ∈ U, a ∈ l → b ∈ l → a ≠ b → a 0 ≠ b 0 ∧ a 1 ≠ b 1)) ∧
      (∀ p ∈ U, T.card ≤ 8 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3.H2 := by
  intro haxis hcore s C hs
  obtain ⟨N₀, hN₀⟩ := hcore s C hs
  refine ⟨max N₀ (16 * s + 1), fun T B hT hnc hBT hB hgen hdel => ?_⟩
  rintro ⟨U, L, hUT, hU, hL, hL4, hdeg⟩
  obtain ⟨hv_glob, hh_glob, hloc⟩ := haxis U L (fun l hl => (hL4 l hl).1)
  let Lv := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0)
  let Lh := L.filter (fun l => ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1)
  let Lo := L.filter (fun l => ∀ a ∈ U, ∀ b ∈ U, a ∈ l → b ∈ l → a ≠ b → a 0 ≠ b 0 ∧ a 1 ≠ b 1)
  have hsub : L ⊆ Lv ∪ Lh ∪ Lo := by
    intro l hl
    by_cases hv : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hl, hv⟩))
    · by_cases hh : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, hh⟩))
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hl, ?_⟩)
        intro a ha b hb hal hbl hab
        exact ⟨fun h0 => hv ⟨a, ha, b, hb, hal, hbl, hab, h0⟩,
          fun h1 => hh ⟨a, ha, b, hb, hal, hbl, hab, h1⟩⟩
  have hcard : L.card ≤ Lv.card + Lh.card + Lo.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le (Lv ∪ Lh) Lo).trans (Nat.add_le_add_right (Finset.card_union_le Lv Lh) _))
  have hUTc : U.card ≤ T.card := Finset.card_le_card hUT
  have hTbig : 16 * s + 1 ≤ T.card := (le_max_right N₀ _).trans hT
  have hLo_card : T.card ^ 2 ≤ 8 * s * Lo.card := by
    have hmul : 4 * s * L.card ≤ 4 * s * Lv.card + 4 * s * Lh.card + 4 * s * Lo.card := by
      have := Nat.mul_le_mul_left (4 * s) hcard
      linarith
    have h1 : 4 * s * Lv.card ≤ s * T.card := by nlinarith
    have h2 : 4 * s * Lh.card ≤ s * T.card := by nlinarith
    have hT2 : 4 * s * T.card ≤ T.card ^ 2 := by nlinarith
    nlinarith
  have hLo_deg : ∀ p ∈ U, T.card ≤ 8 * s * (Lo.filter (p ∈ ·)).card := by
    intro p hp
    obtain ⟨hpv, hph⟩ := hloc p hp
    let Pv := L.filter (fun l => p ∈ l ∧ ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0)
    let Ph := L.filter (fun l => p ∈ l ∧ ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1)
    have hpsub : L.filter (p ∈ ·) ⊆ Pv ∪ Ph ∪ Lo.filter (p ∈ ·) := by
      intro l hl
      obtain ⟨hlL, hpl⟩ := Finset.mem_filter.mp hl
      by_cases hv : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 0 = b 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlL, hpl, hv⟩))
      · by_cases hh : ∃ a ∈ U, ∃ b ∈ U, a ∈ l ∧ b ∈ l ∧ a ≠ b ∧ a 1 = b 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hlL, hpl, hh⟩))
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hlL, ?_⟩, hpl⟩)
          intro a ha b hb hal hbl hab
          exact ⟨fun h0 => hv ⟨a, ha, b, hb, hal, hbl, hab, h0⟩,
            fun h1 => hh ⟨a, ha, b, hb, hal, hbl, hab, h1⟩⟩
    have hpcard : (L.filter (p ∈ ·)).card ≤ Pv.card + Ph.card + (Lo.filter (p ∈ ·)).card :=
      (Finset.card_le_card hpsub).trans
        ((Finset.card_union_le (Pv ∪ Ph) _).trans (Nat.add_le_add_right (Finset.card_union_le Pv Ph) _))
    have hpd := hdeg p hp
    have hpv' : Pv.card ≤ 1 := hpv
    have hph' : Ph.card ≤ 1 := hph
    have hbound : (L.filter (p ∈ ·)).card ≤ 2 + (Lo.filter (p ∈ ·)).card := by omega
    nlinarith
  refine hN₀ T B ((le_max_left N₀ _).trans hT) hnc hBT hB hgen hdel
    ⟨U, Lo, hUT, hU, hLo_card, ?_, hLo_deg⟩
  intro l hl
  obtain ⟨hlL, hobl⟩ := Finset.mem_filter.mp hl
  exact ⟨(hL4 l hlL).1, (hL4 l hlL).2, hobl⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3
