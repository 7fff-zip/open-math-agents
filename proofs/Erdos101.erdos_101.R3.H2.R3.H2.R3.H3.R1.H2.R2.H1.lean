import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2
import Mathlib
open EuclideanGeometry
-- Step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R2
-- Credit: @weed1231
-- The line lemma follows the upstream Erdos211 lemma line_pair_eq (as reproduced in our merged
-- proof of Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R1.H2.R2.H1).

namespace OMA.WeedTwoLines

/-- Two distinct points of a line spanned by two distinct points span the same line. -/
theorem pair_eq {a b p q : ℝ²} (hab : a ≠ b) (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b])
    (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, a, b] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]

end OMA.WeedTwoLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2.H1 := by
  intro T B hW
  classical
  let P : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² := fun q => (T \ B).filter (fun p =>
    q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧ line[ℝ, q.1, q.2.1] ≠ line[ℝ, q.2.2.1, q.2.2.2] ∧
      p ∈ line[ℝ, q.1, q.2.1] ∧ p ∈ line[ℝ, q.2.2.1, q.2.2.2])
  have hsub : T \ B ⊆ (B ×ˢ B ×ˢ B ×ˢ B).biUnion P := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩ := hW p hp
    refine Finset.mem_biUnion.mpr ⟨(a, b, c, d), ?_, ?_⟩
    · simp only [Finset.mem_product]
      exact ⟨ha, hb, hc, hd⟩
    · exact Finset.mem_filter.mpr ⟨hp, hab, hcd, hne, h1, h2⟩
  have hone : ∀ q, (P q).card ≤ 1 := by
    intro q
    rw [Finset.card_le_one]
    intro p hp p' hp'
    simp only [P, Finset.mem_filter] at hp hp'
    obtain ⟨-, hab, hcd, hne, h1, h2⟩ := hp
    obtain ⟨-, -, -, -, h1', h2'⟩ := hp'
    by_contra hpp
    exact hne ((OMA.WeedTwoLines.pair_eq hab h1 h1' hpp).symm.trans
      (OMA.WeedTwoLines.pair_eq hcd h2 h2' hpp))
  calc (T \ B).card ≤ ((B ×ˢ B ×ˢ B ×ˢ B).biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ B ×ˢ B ×ˢ B ×ˢ B, (P q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ B ×ˢ B ×ˢ B ×ˢ B, 1 := Finset.sum_le_sum (fun q _ => hone q)
    _ = B.card ^ 4 := by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, Finset.card_product,
        Finset.card_product]
      ring
