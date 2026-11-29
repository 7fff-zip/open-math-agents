
import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2
import Mathlib

/-!
Four-point lines of the anchor-free set split by slope sign.
Parallel axis lines are disjoint, so they contribute only linearly many lines.
The quadratic density is then carried by a positive-slope family or a negative-slope family.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R5

open EuclideanGeometry
open scoped EuclideanGeometry Classical

private theorem coord0_on {p q r : ℝ²} (h0 : p 0 = q 0) (hr : r ∈ line[ℝ, p, q]) : r 0 = p 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  have hr' : r = (1 - t) • p + t • q := by
    rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hco : r 0 = (1 - t) * p 0 + t * q 0 := by
    rw [hr']
    simp [PiLp.add_apply, PiLp.smul_apply]
  rw [hco, h0]
  ring

private theorem coord1_on {p q r : ℝ²} (h1 : p 1 = q 1) (hr : r ∈ line[ℝ, p, q]) : r 1 = p 1 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  have hr' : r = (1 - t) • p + t • q := by
    rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    module
  have hco : r 1 = (1 - t) * p 1 + t * q 1 := by
    rw [hr']
    simp [PiLp.add_apply, PiLp.smul_apply]
  rw [hco, h1]
  ring

private theorem same0_mem {p q r : ℝ²} (h0 : p 0 = q 0) (hpq : p ≠ q) (hr : r 0 = p 0) :
    r ∈ line[ℝ, p, q] := by
  have hy : p 1 ≠ q 1 := by
    intro h
    apply hpq
    ext i
    fin_cases i <;> simp [h0, h]
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  ext i
  fin_cases i
  · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, h0, hr]
  · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    field_simp [sub_ne_zero.mpr hy]
    ring

private theorem same1_mem {p q r : ℝ²} (h1 : p 1 = q 1) (hpq : p ≠ q) (hr : r 1 = p 1) :
    r ∈ line[ℝ, p, q] := by
  have hx : p 0 ≠ q 0 := by
    intro h
    apply hpq
    ext i
    fin_cases i <;> simp [h1, h]
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  ext i
  fin_cases i
  · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]
    field_simp [sub_ne_zero.mpr hx]
    ring
  · simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, h1, hr]

private theorem line_of_two {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) :
    line[ℝ, a, b] = L := by
  obtain ⟨⟨p, _, q, _, hpq, rfl⟩, _⟩ := hL
  have hfinL : Module.finrank ℝ (line[ℝ, p, q]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hfinab : Module.finrank ℝ (line[ℝ, a, b]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hab)
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ a b) ha).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem ha hb)
  · exact hfinab.trans hfinL.symm

private theorem filter_card_four {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (U.filter (fun p => p ∈ L)).card = 4 := by
  have hL' := hL
  dsimp only [linesWithPointsFor] at hL'
  have hncard : ((L : Set ℝ²) ∩ (U : Set ℝ²)).ncard = 4 := hL'.2
  have hfilt : ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) =
      (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, hfilt, hncard]

private theorem axis_card {U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (coord : ℝ² → ℝ)
    (hon : ∀ {p q r : ℝ²}, coord p = coord q → r ∈ line[ℝ, p, q] → coord r = coord p)
    (hmem : ∀ {p q r : ℝ²}, coord p = coord q → p ≠ q → coord r = coord p → r ∈ line[ℝ, p, q]) :
    4 * (A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ coord p = coord q)).card ≤
      U.card := by
  classical
  let Av := A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ coord p = coord q)
  let f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => U.filter (fun x => x ∈ L)
  have hdisj : ∀ L ∈ Av, ∀ M ∈ Av, L ≠ M → Disjoint (f L) (f M) := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro x hxL hxM
    obtain ⟨p, _, q, _, hpL, hqL, hpq, hcq⟩ := (Finset.mem_filter.mp hL).2
    obtain ⟨p', _, q', _, hpL', hqL', hpq', hcq'⟩ := (Finset.mem_filter.mp hM).2
    have hxL' : x ∈ L := (Finset.mem_filter.mp hxL).2
    have hxM' : x ∈ M := (Finset.mem_filter.mp hxM).2
    have hLp : line[ℝ, p, q] = L := line_of_two (hA L (Finset.mem_filter.mp hL).1) hpL hqL hpq
    have hMp : line[ℝ, p', q'] = M := line_of_two (hA M (Finset.mem_filter.mp hM).1) hpL' hqL' hpq'
    have hx0 : coord x = coord p := hon hcq (hLp ▸ hxL')
    have hx0' : coord x = coord p' := hon hcq' (hMp ▸ hxM')
    have hp'mem : p' ∈ L := by
      rw [← hLp]
      exact hmem hcq hpq (hx0'.symm.trans hx0)
    have hqLine : q' ∈ line[ℝ, p', q'] := by
      rw [hMp]
      exact hqL'
    have hq0 : coord q' = coord p' := hon hcq' hqLine
    have hq'mem : q' ∈ L := by
      rw [← hLp]
      exact hmem hcq hpq (hq0.trans (hx0'.symm.trans hx0))
    have hline' : line[ℝ, p', q'] = L :=
      line_of_two (hA L (Finset.mem_filter.mp hL).1) hp'mem hq'mem hpq'
    exact hne (hline'.symm.trans hMp)
  have hbi : (Av.biUnion f).card = ∑ L ∈ Av, (f L).card := Finset.card_biUnion hdisj
  have hfour : ∀ L ∈ Av, (f L).card = 4 := by
    intro L hL
    exact filter_card_four (hA L (Finset.mem_filter.mp hL).1)
  have hsum : ∑ L ∈ Av, (f L).card = 4 * Av.card := by
    rw [Finset.sum_congr rfl (fun L hL => hfour L hL), Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  have hsub : Av.biUnion f ⊆ U := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp hxL).1
  refine le_of_eq_of_le ?_ (Finset.card_le_card hsub)
  rw [hbi, hsum]

private theorem one_side {t s a b : ℕ} (h : t ^ 2 ≤ 2 * s * (a + b)) :
    t ^ 2 ≤ 4 * s * a ∨ t ^ 2 ≤ 4 * s * b := by
  by_contra hnot
  push_neg at hnot
  have h1 : 4 * s * a + 1 ≤ t ^ 2 := by omega
  have h2 : 4 * s * b + 1 ≤ t ^ 2 := by omega
  nlinarith

private theorem four_finite (U : Finset ℝ²) : (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  apply (U.finite_toSet.image2 (fun p q => line[ℝ, p, q]) U.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

def H1 : Prop :=
∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∃ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
          0 < (q 0 - p 0) * (q 1 - p 1)) ∧
      T.card ^ 2 ≤ 4 * s * A.card) →
    False

def H2 : Prop :=
∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard →
    let U := T \ B
    T.card ≤ 2 * U.card →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∃ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
        ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
          (q 0 - p 0) * (q 1 - p 1) < 0) ∧
      T.card ^ 2 ≤ 4 * s * A.card) →
    False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N1, k1⟩ := h1 s C hs
  obtain ⟨N2, k2⟩ := h2 s C hs
  refine ⟨max N1 (max N2 (2 * s + 1)), ?_⟩
  intro T B hN hcap hBT hBcard hgen hclean hdense U hUsize hUdense hcap2 h4dist
  have hfin := four_finite U
  let A := hfin.toFinset
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²) := fun L hL => hfin.mem_toFinset.mp hL
  have hAcard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = A.card :=
    Set.ncard_eq_toFinset_card _ hfin
  let Av := A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0)
  let Ah := A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1)
  let Apos := A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    0 < (q 0 - p 0) * (q 1 - p 1))
  let Aneg := A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    (q 0 - p 0) * (q 1 - p 1) < 0)
  have hv4 : 4 * Av.card ≤ T.card :=
    (axis_card hA (fun p => p 0) coord0_on same0_mem).trans
      (Finset.card_le_card Finset.sdiff_subset)
  have hh4 : 4 * Ah.card ≤ T.card :=
    (axis_card hA (fun p => p 1) coord1_on same1_mem).trans
      (Finset.card_le_card Finset.sdiff_subset)
  have hsub : A ⊆ (Av ∪ Ah) ∪ (Apos ∪ Aneg) := by
    intro L hL
    by_cases hv : ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hv⟩))
    by_cases hh : ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hh⟩))
    obtain ⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩ := hA L hL
    have hpL : p ∈ line[ℝ, p, q] := left_mem_affineSpan_pair ℝ p q
    have hqL : q ∈ line[ℝ, p, q] := right_mem_affineSpan_pair ℝ p q
    have hnot0 : p 0 ≠ q 0 := fun h => hv ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩
    have hnot1 : p 1 ≠ q 1 := fun h => hh ⟨p, hp, q, hq, hpL, hqL, hpq, h⟩
    have hprod : (q 0 - p 0) * (q 1 - p 1) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hnot0.symm) (sub_ne_zero.mpr hnot1.symm)
    rcases lt_or_gt_of_ne hprod with hlt | hgt
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hL, ⟨p, hp, q, hq, hpL, hqL, hpq, hlt⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hL, ⟨p, hp, q, hq, hpL, hqL, hpq, hgt⟩⟩))
  have hsplit : A.card ≤ Av.card + Ah.card + (Apos.card + Aneg.card) :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le Av Ah) (Finset.card_union_le Apos Aneg)))
  have hTbig : 2 * s + 1 ≤ T.card :=
    (le_max_right N2 (2 * s + 1)).trans ((le_max_right N1 (max N2 (2 * s + 1))).trans hN)
  have hden : 3 * T.card ^ 2 ≤ 4 * s * A.card := by
    rw [hAcard] at hUdense
    exact hUdense
  have hbad : 4 * s * (Av.card + Ah.card) ≤ 2 * s * T.card := by nlinarith
  have h2sT : 2 * s * T.card < T.card ^ 2 := by nlinarith
  have hslant : T.card ^ 2 ≤ 2 * s * (Apos.card + Aneg.card) := by
    have h4 : 4 * s * A.card ≤ 4 * s * (Av.card + Ah.card) + 4 * s * (Apos.card + Aneg.card) := by
      nlinarith
    nlinarith
  have hposmem : ∀ L ∈ Apos, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ 0 < (q 0 - p 0) * (q 1 - p 1) := by
    intro L hL
    exact ⟨hA L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩
  have hnegmem : ∀ L ∈ Aneg, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ (q 0 - p 0) * (q 1 - p 1) < 0 := by
    intro L hL
    exact ⟨hA L (Finset.mem_filter.mp hL).1, (Finset.mem_filter.mp hL).2⟩
  rcases one_side hslant with hpos | hneg
  · exact k1 T B ((le_max_left N1 (max N2 (2 * s + 1))).trans hN) hcap hBT hBcard hgen hclean
      hdense hUsize hUdense hcap2 h4dist ⟨Apos, hposmem, hpos⟩
  · exact k2 T B ((le_max_left N2 (2 * s + 1)).trans ((le_max_right N1 _).trans hN)) hcap hBT
      hBcard hgen hclean hdense hUsize hUdense hcap2 h4dist ⟨Aneg, hnegmem, hneg⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R5
