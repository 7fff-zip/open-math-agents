import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R1
import Mathlib

-- Step Erdos101.erdos_101.R3.H2.R7.H2.R1.H2.R1.H1: a random 2-coloring of the anchors. For S inside B
-- let D true = S, D false = B \ S and X i be the points p of U with W p inside D i; the X i are
-- disjoint because each W p is nonempty. For a line L of A, fix two of its four points of U as T L.
-- If S meets X L, the union of the W p over the four points p of U on L, exactly in the union of the
-- W q for the two points q outside T L, then the points of X false on L are exactly T L and those of
-- X true are the other two, so L is an ordinary line of both X i. Since |X L| <= 16, this trace
-- condition holds for at least 2 ^ |B| / 65536 sets S, and averaging over S gives the bound.

namespace OMAStepE101TwoColor

open Finset EuclideanGeometry
open scoped Classical

/-- Subsets of `s` with a prescribed trace on `B ⊆ s`. -/
theorem card_trace {α : Type*} [DecidableEq α] (s B U : Finset α) (hB : B ⊆ s) (hU : U ⊆ B) :
    (s.powerset.filter (fun V => V ∩ B = U)).card = 2 ^ (s.card - B.card) := by
  have h : (s.powerset.filter (fun V => V ∩ B = U)).card = (s \ B).powerset.card := by
    refine Finset.card_nbij' (fun V => V \ B) (fun W => W ∪ U) ?_ ?_ ?_ ?_
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
      exact Finset.sdiff_subset_sdiff hV.1 le_rfl
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.union_subset (hW.trans Finset.sdiff_subset) (hU.trans hB), ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact absurd hxB (Finset.mem_sdiff.mp (hW hx)).2
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hU hx⟩
    · intro V hV
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq] at hV
      show V \ B ∪ U = V
      rw [← hV.2, Finset.sdiff_union_inter]
    · intro W hW
      simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff,
        Finset.coe_subset] at hW
      show (W ∪ U) \ B = W
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxB⟩
        · exact hx
        · exact absurd (hU hx) hxB
      · intro hx
        exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hW hx)).2⟩
  rw [h, Finset.card_powerset, Finset.card_sdiff_of_subset hB]

theorem line_eq_of_mem {a b p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) : line[ℝ, a, b] = line[ℝ, p, q] := by
  have hcol : Collinear ℝ ({p, q, a, b} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  apply le_antisymm
  · apply affineSpan_pair_le_of_mem_of_mem
    · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    · exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
  · exact affineSpan_pair_le_of_mem_of_mem hp hq

theorem ncard_inter_eq (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
    ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))).ncard =
      (T.filter fun p => p ∈ L).card := by
  have h : ((L : Set (EuclideanSpace ℝ (Fin 2))) ∩ (T : Set (EuclideanSpace ℝ (Fin 2)))) =
      ((T.filter fun p => p ∈ L : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
    ext p
    simp [and_comm]
  rw [h, Set.ncard_coe_finset]

/-- A line through two distinct points of a finite set carrying exactly two of its points. -/
theorem mem_lines_two (X : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) (a b : EuclideanSpace ℝ (Fin 2))
    (hab : a ≠ b) (hL : L = line[ℝ, a, b])
    (h2 : X.filter (fun p => p ∈ L) = {a, b}) :
    L ∈ linesWithPointsFor 2 (X : Set (EuclideanSpace ℝ (Fin 2))) := by
  have ha : a ∈ X := (mem_filter.mp (h2 ▸ mem_insert_self a {b} :
    a ∈ X.filter (fun p => p ∈ L))).1
  have hb : b ∈ X := (mem_filter.mp (h2 ▸ mem_insert_of_mem (mem_singleton_self b) :
    b ∈ X.filter (fun p => p ∈ L))).1
  dsimp only [linesWithPointsFor]
  refine ⟨⟨a, mem_coe.mpr ha, b, mem_coe.mpr hb, hab, hL.symm⟩, ?_⟩
  rw [ncard_inter_eq, h2, card_pair hab]

theorem count_line (B Y X : Finset (EuclideanSpace ℝ (Fin 2))) (hXB : X ⊆ B) (hYX : Y ⊆ X)
    (hX : X.card ≤ 16) :
    2 ^ B.card ≤ 65536 * (B.powerset.filter (fun S => S ∩ X = Y)).card := by
  rw [card_trace B X Y hXB hYX]
  have hle := card_le_card hXB
  calc 2 ^ B.card ≤ 2 ^ (16 + (B.card - X.card)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 65536 * 2 ^ (B.card - X.card) := by
        rw [pow_add]
        norm_num

theorem two_color (U B : Finset (EuclideanSpace ℝ (Fin 2)))
    (W : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)))
    (A : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))
    (hW : ∀ p ∈ U, (W p).Nonempty ∧ W p ⊆ B ∧ (W p).card ≤ 4)
    (hdis : ∀ L ∈ A, ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ D X : Bool → Finset (EuclideanSpace ℝ (Fin 2)),
      Disjoint (D false) (D true) ∧ Disjoint (X false) (X true) ∧
      (∀ i, D i ⊆ B ∧ X i ⊆ U ∧ ∀ p ∈ X i, W p ⊆ D i) ∧
      ∃ F : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))), F ⊆ A ∧
        (∀ L ∈ F, ∀ i, L ∈ linesWithPointsFor 2 (X i : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        A.card ≤ 65536 * F.card := by
  have hU4 : ∀ L ∈ A, (U.filter (fun p => p ∈ L)).card = 4 := by
    intro L hL
    have h := hA L hL
    dsimp only [linesWithPointsFor] at h
    rw [← ncard_inter_eq]
    exact h.2
  have hT : ∀ L ∈ A, ∃ T ⊆ U.filter (fun p => p ∈ L), T.card = 2 := by
    intro L hL
    exact exists_subset_card_eq (by rw [hU4 L hL]; norm_num)
  choose! T hTsub hT2 using hT
  have hXB : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      (U.filter (fun p => p ∈ L)).biUnion W ⊆ B := by
    intro L
    exact biUnion_subset.mpr (fun p hp => (hW p (mem_filter.mp hp).1).2.1)
  have hYX : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      ((U.filter (fun p => p ∈ L)) \ T L).biUnion W ⊆ (U.filter (fun p => p ∈ L)).biUnion W :=
    fun L => biUnion_subset_biUnion_of_subset_left W sdiff_subset
  have hX16 : ∀ L ∈ A, ((U.filter (fun p => p ∈ L)).biUnion W).card ≤ 16 := by
    intro L hL
    calc ((U.filter (fun p => p ∈ L)).biUnion W).card
        ≤ ∑ p ∈ U.filter (fun p => p ∈ L), (W p).card := card_biUnion_le
      _ ≤ ∑ p ∈ U.filter (fun p => p ∈ L), 4 :=
          sum_le_sum (fun p hp => (hW p (mem_filter.mp hp).1).2.2)
      _ = 16 := by rw [sum_const, hU4 L hL, smul_eq_mul]
  have hsum : ∑ S ∈ B.powerset, A.card ≤ ∑ S ∈ B.powerset, 65536 * (A.filter (fun L =>
      S ∩ (U.filter (fun p => p ∈ L)).biUnion W =
        ((U.filter (fun p => p ∈ L)) \ T L).biUnion W)).card := by
    rw [sum_const, card_powerset, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    calc 2 ^ B.card * A.card = ∑ L ∈ A, 2 ^ B.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ A, 65536 * ∑ S ∈ B.powerset, if S ∩ (U.filter (fun p => p ∈ L)).biUnion W =
            ((U.filter (fun p => p ∈ L)) \ T L).biUnion W then 1 else 0 := by
          apply sum_le_sum
          intro L hL
          rw [← card_filter]
          exact count_line B _ _ (hXB L) (hYX L) (hX16 L hL)
  obtain ⟨S, hS, hle⟩ := exists_le_of_sum_le ⟨∅, empty_mem_powerset B⟩ hsum
  have hSB := mem_powerset.mp hS
  let D : Bool → Finset (EuclideanSpace ℝ (Fin 2)) := fun i => if i then S else B \ S
  have hDf : D false = B \ S := rfl
  have hDt : D true = S := rfl
  refine ⟨D, fun i => U.filter (fun p => W p ⊆ D i), ?_, ?_, ?_, A.filter (fun L =>
      S ∩ (U.filter (fun p => p ∈ L)).biUnion W =
        ((U.filter (fun p => p ∈ L)) \ T L).biUnion W), filter_subset _ _, ?_, hle⟩
  · rw [hDf, hDt]
    exact sdiff_disjoint
  · rw [disjoint_left]
    intro p hpf hpt
    have hf := (mem_filter.mp hpf)
    have ht := (mem_filter.mp hpt)
    rw [hDf] at hf
    rw [hDt] at ht
    obtain ⟨x, hx⟩ := (hW p hf.1).1
    exact (mem_sdiff.mp (hf.2 hx)).2 (ht.2 hx)
  · intro i
    refine ⟨?_, filter_subset _ _, fun p hp => (mem_filter.mp hp).2⟩
    cases i
    · rw [hDf]
      exact sdiff_subset
    · rw [hDt]
      exact hSB
  · intro L hLF i
    obtain ⟨hL, hgood⟩ := mem_filter.mp hLF
    have hTL := hTsub L hL
    have hTc := hT2 L hL
    -- points of T L have their anchors outside S, the other two inside S
    have hin : ∀ p ∈ T L, W p ⊆ B \ S := by
      intro p hp x hx
      have hpUL := mem_filter.mp (hTL hp)
      refine mem_sdiff.mpr ⟨(hW p hpUL.1).2.1 hx, fun hxS => ?_⟩
      have hxX : x ∈ (U.filter (fun p => p ∈ L)).biUnion W := mem_biUnion.mpr ⟨p, hTL hp, hx⟩
      have hxY : x ∈ ((U.filter (fun p => p ∈ L)) \ T L).biUnion W := by
        rw [← hgood]
        exact mem_inter.mpr ⟨hxS, hxX⟩
      obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hxY
      obtain ⟨hqUL, hqT⟩ := mem_sdiff.mp hq
      have hqUL' := mem_filter.mp hqUL
      have hpq : p ≠ q := fun h => hqT (h ▸ hp)
      exact disjoint_left.mp (hdis L hL p hpUL.1 q hqUL'.1 hpq hpUL.2 hqUL'.2) hx hxq
    have hout : ∀ q ∈ (U.filter (fun p => p ∈ L)) \ T L, W q ⊆ S := by
      intro q hq x hx
      have hxY : x ∈ ((U.filter (fun p => p ∈ L)) \ T L).biUnion W := mem_biUnion.mpr ⟨q, hq, hx⟩
      rw [← hgood] at hxY
      exact (mem_inter.mp hxY).1
    have hrest : ((U.filter (fun p => p ∈ L)) \ T L).card = 2 := by
      rw [card_sdiff_of_subset hTL, hU4 L hL, hTc]
    -- L is the line through any two distinct points of U on it
    have hLline : ∀ a b, a ≠ b → a ∈ L → b ∈ L → L = line[ℝ, a, b] := by
      intro a b hab ha hb
      have h := hA L hL
      dsimp only [linesWithPointsFor] at h
      obtain ⟨⟨c, _, d, _, _, hcd⟩, _⟩ := h
      rw [← hcd] at ha hb ⊢
      exact line_eq_of_mem hab ha hb
    cases i
    · obtain ⟨a, b, hab, hTab⟩ := card_eq_two.mp hTc
      have hfilt : (U.filter (fun p => W p ⊆ D false)).filter (fun p => p ∈ L) = {a, b} := by
        rw [← hTab]
        ext x
        simp only [mem_filter]
        constructor
        · rintro ⟨⟨hxU, hxW⟩, hxL⟩
          by_contra hxT
          have hxo := hout x (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxU, hxL⟩, hxT⟩)
          rw [hDf] at hxW
          obtain ⟨y, hy⟩ := (hW x hxU).1
          exact (mem_sdiff.mp (hxW hy)).2 (hxo hy)
        · intro hxT
          have hxUL := mem_filter.mp (hTL hxT)
          refine ⟨⟨hxUL.1, ?_⟩, hxUL.2⟩
          rw [hDf]
          exact hin x hxT
      have ha : a ∈ T L := by rw [hTab]; exact mem_insert_self a {b}
      have hb : b ∈ T L := by rw [hTab]; exact mem_insert_of_mem (mem_singleton_self b)
      exact mem_lines_two _ L a b hab
        (hLline a b hab (mem_filter.mp (hTL ha)).2 (mem_filter.mp (hTL hb)).2) hfilt
    · obtain ⟨a, b, hab, hRab⟩ := card_eq_two.mp hrest
      have hfilt : (U.filter (fun p => W p ⊆ D true)).filter (fun p => p ∈ L) = {a, b} := by
        rw [← hRab]
        ext x
        simp only [mem_filter, mem_sdiff]
        constructor
        · rintro ⟨⟨hxU, hxW⟩, hxL⟩
          refine ⟨⟨hxU, hxL⟩, fun hxT => ?_⟩
          have hxi := hin x hxT
          rw [hDt] at hxW
          obtain ⟨y, hy⟩ := (hW x hxU).1
          exact (mem_sdiff.mp (hxi hy)).2 (hxW hy)
        · rintro ⟨⟨hxU, hxL⟩, hxT⟩
          refine ⟨⟨hxU, ?_⟩, hxL⟩
          rw [hDt]
          exact hout x (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxU, hxL⟩, hxT⟩)
      have ha : a ∈ (U.filter (fun p => p ∈ L)) \ T L := by
        rw [hRab]
        exact mem_insert_self a {b}
      have hb : b ∈ (U.filter (fun p => p ∈ L)) \ T L := by
        rw [hRab]
        exact mem_insert_of_mem (mem_singleton_self b)
      exact mem_lines_two _ L a b hab
        (hLline a b hab (mem_filter.mp (mem_sdiff.mp ha).1).2
          (mem_filter.mp (mem_sdiff.mp hb).1).2) hfilt

end OMAStepE101TwoColor

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R1.H1 :=
  fun U B W A hW hdis hA => OMAStepE101TwoColor.two_color U B W A hW hdis hA
