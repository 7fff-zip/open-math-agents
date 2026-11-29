import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1
import Mathlib
namespace OMAProof72894H1
open EuclideanGeometry
open scoped Classical
lemma lsymm (a b : ℝ²) : line[ℝ, a, b] = line[ℝ, b, a] := by rw [Set.pair_comm]

lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma l4_det {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ line[ℝ, p, q] = L := by
  obtain ⟨⟨p, hp, q, hq, hpq, he⟩, -⟩ := h
  exact ⟨p, hp, q, hq, hpq, he⟩

/-- A fibre bound: points of `S` on a four-point line. -/
lemma fib4 {α : Type*} {S : Finset ℝ²} (s : Finset α) (g : α → ℝ²)
    (L : AffineSubspace ℝ ℝ²)
    (hg : ∀ x ∈ s, g x ∈ S ∧ g x ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hinj : Set.InjOn g s) : s.card ≤ 4 := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · rw [← l4_four (hg x hx).2.2]
    exact Finset.card_le_card_of_injOn g
      (fun y hy => Finset.mem_filter.mpr ⟨(hg y hy).1, (hg y hy).2.1⟩) hinj

lemma line_cap {W : Finset ℝ²} (hnc : NonCollinearFor 5 (W : Set ℝ²)) (a b : ℝ²) :
    (W.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra h
  push Not at h
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq
    (show 5 ≤ (W.filter (fun p => p ∈ line[ℝ, a, b])).card by omega)
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  apply hnc (T : Set ℝ²) (fun x hx => (Finset.mem_filter.mp (hT hx)).1) T.finite_toSet
    (by rw [Set.ncard_coe_finset, hTc])
  exact hLcol.subset (fun x hx => (Finset.mem_filter.mp (hT hx)).2)

theorem main : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1.H1 := by
  intro W B hnc hBW A _hsplit hA4 hAint hA
  set P := A.biUnion (fun L => W.filter (fun p => p ∈ L)) with hP
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (W.filter (fun p => p ∈ L)).offDiag) := by
    intro L1 h1 L2 h2 hne
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨p, q⟩ hx hy
    rw [Finset.mem_offDiag] at hx hy
    have hle := hAint L1 h1 L2 h2 hne
    exact hx.2.2 (Finset.card_le_one.mp hle p (Finset.mem_inter.mpr ⟨hx.1, hy.1⟩) q
      (Finset.mem_inter.mpr ⟨hx.2.1, hy.2.1⟩))
  have hsub1 : A.biUnion (fun L => (W.filter (fun p => p ∈ L)).offDiag) ⊆ P.offDiag := by
    intro x hx
    obtain ⟨L, hL, hx⟩ := Finset.mem_biUnion.mp hx
    rw [Finset.mem_offDiag] at hx ⊢
    exact ⟨Finset.mem_biUnion.mpr ⟨L, hL, hx.1⟩, Finset.mem_biUnion.mpr ⟨L, hL, hx.2.1⟩, hx.2.2⟩
  have h12 : 12 * A.card ≤ P.card * P.card := by
    have h1 := Finset.card_le_card hsub1
    rw [Finset.card_biUnion hdisj, Finset.offDiag_card] at h1
    have hs : ∑ L ∈ A, ((W.filter (fun p => p ∈ L)).offDiag).card = ∑ _L ∈ A, 12 :=
      Finset.sum_congr rfl (fun L hL => by rw [Finset.offDiag_card, hA4 L hL])
    rw [hs, Finset.sum_const, smul_eq_mul] at h1
    calc 12 * A.card = A.card * 12 := mul_comm _ _
      _ ≤ P.card * P.card - P.card := h1
      _ ≤ P.card * P.card := Nat.sub_le _ _
  have hquad : ∀ p ∈ P, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] := by
    intro p hp
    obtain ⟨L, hL, hpL⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨-, -, -, p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, hc4, h1L, h2L, h3L, h4L,
      a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄, hsB, -,
      n1, q1a, q1c, n2, q2a, q2c, n3, q3a, q3c, n4, q4a, q4c⟩ := hA L hL
    have heq : W.filter (fun p => p ∈ L) = {p₁, p₂, p₃, p₄} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp₁).1, h1L⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp₂).1, h2L⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp₃).1, h3L⟩
        · exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp₄).1, h4L⟩
      · rw [hc4, hA4 L hL]
    rw [heq] at hpL
    have hB : ∀ x ∈ ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃, a₄, b₄, c₄, d₄} :
        Finset ℝ²), x ∈ B := fun x hx => hsB hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpL
    rcases hpL with rfl | rfl | rfl | rfl
    · exact ⟨a₁, hB _ (by simp), b₁, hB _ (by simp), c₁, hB _ (by simp), d₁, hB _ (by simp),
        n1, q1a, q1c⟩
    · exact ⟨a₂, hB _ (by simp), b₂, hB _ (by simp), c₂, hB _ (by simp), d₂, hB _ (by simp),
        n2, q2a, q2c⟩
    · exact ⟨a₃, hB _ (by simp), b₃, hB _ (by simp), c₃, hB _ (by simp), d₃, hB _ (by simp),
        n3, q3a, q3c⟩
    · exact ⟨a₄, hB _ (by simp), b₄, hB _ (by simp), c₄, hB _ (by simp), d₄, hB _ (by simp),
        n4, q4a, q4c⟩
  have hnotB : ∀ p ∈ P, p ∉ B := by
    intro p hp hpB
    obtain ⟨L, hL, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (hA L hL).2.1 p hpB (Finset.mem_filter.mp hpL).2
  have hPW : P ⊆ W := fun p hp => by
    obtain ⟨L, _, hpL⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpL).1
  have hR4 : ∀ p ∈ P, 4 ≤ ((B ×ˢ B).filter
      (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2])).card := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hne, hpab, hpcd⟩ := hquad p hp
    have hpB := hnotB p hp
    have hab : a ≠ b := by
      rintro rfl
      rw [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] at hpab
      exact hpB (hpab ▸ ha)
    have hcd : c ≠ d := by
      rintro rfl
      rw [Set.pair_eq_singleton, AffineSubspace.mem_affineSpan_singleton] at hpcd
      exact hpB (hpcd ▸ hc)
    have hs1 : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)).card = 2 :=
      Finset.card_pair (by simp [hab])
    have hs2 : ({(c, d), (d, c)} : Finset (ℝ² × ℝ²)).card = 2 :=
      Finset.card_pair (by simp [hcd])
    have hdj : Disjoint ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) {(c, d), (d, c)} := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have e1 : line[ℝ, x.1, x.2] = line[ℝ, a, b] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · rfl
        · exact lsymm b a
      have e2 : line[ℝ, x.1, x.2] = line[ℝ, c, d] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · rfl
        · exact lsymm d c
      exact hne (e1.symm.trans e2)
    have hsub : ({(a, b), (b, a)} : Finset (ℝ² × ℝ²)) ∪ {(c, d), (d, c)} ⊆
        (B ×ˢ B).filter (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2]) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | (rfl | rfl)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab, hpab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩, hab.symm,
          by show p ∈ line[ℝ, b, a]; rw [lsymm]; exact hpab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc, hd⟩, hcd, hpcd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd, hc⟩, hcd.symm,
          by show p ∈ line[ℝ, d, c]; rw [lsymm]; exact hpcd⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdj, hs1, hs2] at h4
    exact h4
  have hdc : ∑ p ∈ P, ((B ×ˢ B).filter
      (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2])).card =
      ∑ ab ∈ B ×ˢ B, (P.filter (fun p => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2])).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hcap2 : ∀ ab ∈ B ×ˢ B,
      (P.filter (fun p => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2])).card ≤ 2 := by
    intro ab hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    by_cases hne : ab.1 = ab.2
    · simp [hne]
    · have hcap := line_cap hnc ab.1 ab.2
      have hsub : P.filter (fun p => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2]) ∪ {ab.1, ab.2} ⊆
          W.filter (fun p => p ∈ line[ℝ, ab.1, ab.2]) := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨hxP, -, hxl⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hPW hxP, hxl⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h
          · rw [h]; exact Finset.mem_filter.mpr ⟨hBW ha, left_mem_affineSpan_pair ℝ _ _⟩
          · rw [h]; exact Finset.mem_filter.mpr ⟨hBW hb, right_mem_affineSpan_pair ℝ _ _⟩
      have hdj : Disjoint (P.filter (fun p => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2]))
          {ab.1, ab.2} := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        have hxB : x ∈ B := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          rcases hx2 with h | h
          · rw [h]; exact ha
          · rw [h]; exact hb
        exact hnotB x (Finset.mem_filter.mp hx).1 hxB
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdj, Finset.card_pair hne] at h1
      omega
  have hPB : 2 * P.card ≤ B.card * B.card := by
    have s1 : 4 * P.card ≤ ∑ p ∈ P, ((B ×ˢ B).filter
        (fun ab : ℝ² × ℝ² => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2])).card := by
      calc 4 * P.card = ∑ _p ∈ P, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hR4
    have s2 : ∑ ab ∈ B ×ˢ B, (P.filter (fun p => ab.1 ≠ ab.2 ∧ p ∈ line[ℝ, ab.1, ab.2])).card ≤
        ∑ _ab ∈ B ×ˢ B, 2 := Finset.sum_le_sum hcap2
    rw [Finset.sum_const, smul_eq_mul, Finset.card_product] at s2
    rw [hdc] at s1
    have : 4 * P.card ≤ 2 * (B.card * B.card) := by linarith
    omega
  have hfin : 48 * A.card ≤ B.card ^ 4 := by
    have h3 : (2 * P.card) * (2 * P.card) ≤ (B.card * B.card) * (B.card * B.card) :=
      Nat.mul_le_mul hPB hPB
    calc 48 * A.card = 4 * (12 * A.card) := by ring
      _ ≤ 4 * (P.card * P.card) := Nat.mul_le_mul_left _ h12
      _ = (2 * P.card) * (2 * P.card) := by ring
      _ ≤ _ := h3
      _ = B.card ^ 4 := by ring
  exact_mod_cast hfin

end OMAProof72894H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R3_H2_R1_H2_R1_H4_R1.H1 := OMAProof72894H1.main
