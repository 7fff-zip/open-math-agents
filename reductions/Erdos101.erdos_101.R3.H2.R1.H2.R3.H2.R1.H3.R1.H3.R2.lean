import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1

-- Reduction of step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R1.H3.
-- The lines of A' are split in three classes: lines through a point of B (settled in main
-- by counting: they number at most |B| |V|, which is O(n^(3/2))), lines avoiding B on which
-- two points of V share an anchor of B (H1), and lines avoiding B with no shared anchor (H2).
-- main regularizes (pruning V0 to points of large degree) to pass to the class that carries
-- a third of the lines.

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R2

open EuclideanGeometry
open Classical

def H1 : Prop := (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        η * (V.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', (∀ b ∈ B, b ∉ L) ∧
          ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
            ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
              p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c]) →
        (∀ L ∈ A', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        False)

def H2 : Prop := (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S) →
  (∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S) →
  (∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    ∀ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      ∀ A' : Finset (AffineSubspace ℝ ℝ²),
        η * (V.card : ℝ) ^ 2 ≤ A'.card →
        (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1) →
        (∀ L ∈ A', (∀ b ∈ B, b ∉ L) ∧
          ¬ ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
            ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
              p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c]) →
        (∀ L ∈ A', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        False)

lemma line_eq_of_two {x y p q : ℝ²} (hxy : x ≠ y) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y]) :
    line[ℝ, p, q] = line[ℝ, x, y] := by
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
  · apply Submodule.eq_of_le_of_finrank_eq
    · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
    · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair]
      rw [finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hxy)]
  · exact ⟨p, left_mem_affineSpan_pair ℝ p q⟩
  · exact affineSpan_pair_le_of_mem_of_mem hp hq

lemma line_of_mem_lines {k : ℕ} {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ EuclideanGeometry.linesWithPointsFor k S) (hpq : p ≠ q) (hp : p ∈ L) (hq : q ∈ L) :
    L = line[ℝ, p, q] := by
  obtain ⟨⟨x, _, y, _, hxy, rfl⟩, _⟩ := hL
  exact (line_eq_of_two hxy hpq hp hq).symm

lemma deg_le_of_disjoint {S : Set ℝ²} {V0 V1 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {p : ℝ²} (hp : p ∈ V0) (hd : Disjoint V0 V1)
    (hA : ∀ L ∈ A, L ∈ EuclideanGeometry.linesWithPointsFor 4 S ∧
      (V1.filter (fun q => q ∈ L)).card = 1) :
    (A.filter (fun L => p ∈ L)).card ≤ V1.card := by
  have hsub : A.filter (fun L => p ∈ L) ⊆ V1.image (fun q => line[ℝ, p, q]) := by
    intro L hL
    rw [Finset.mem_filter] at hL
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by rw [(hA L hL.1).2]; norm_num : 0 < (V1.filter (fun q => q ∈ L)).card)
    rw [Finset.mem_filter] at hq
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hd hp (h ▸ hq.1)
    exact Finset.mem_image.mpr ⟨q, hq.1, (line_of_mem_lines (hA L hL.1).1 hpq hL.2 hq.2).symm⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma meets_card_le {S : Set ℝ²} {V0 B : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hd : Disjoint V0 B)
    (hA : ∀ L ∈ A, L ∈ EuclideanGeometry.linesWithPointsFor 4 S ∧
      (V0.filter (fun q => q ∈ L)).card = 1 ∧ ∃ b ∈ B, b ∈ L) :
    A.card ≤ B.card * V0.card := by
  have hsub : A ⊆ (B ×ˢ V0).image (fun x => line[ℝ, x.1, x.2]) := by
    intro L hL
    obtain ⟨q, hq⟩ := Finset.card_pos.mp
      (by rw [(hA L hL).2.1]; norm_num : 0 < (V0.filter (fun q => q ∈ L)).card)
    rw [Finset.mem_filter] at hq
    obtain ⟨b, hb, hbL⟩ := (hA L hL).2.2
    have hbq : b ≠ q := fun h => Finset.disjoint_left.mp hd hq.1 (h ▸ hb)
    exact Finset.mem_image.mpr ⟨(b, q), Finset.mem_product.mpr ⟨hb, hq.1⟩,
      (line_of_mem_lines (hA L hL).1 hbq hbL hq.2).symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_product _ _).le)

lemma regularize (η : ℝ) (hη : 0 < η) (n : ℕ) (V0 : Finset ℝ²)
    (A : Finset (AffineSubspace ℝ ℝ²)) (hV0 : V0.card ≤ n)
    (hone : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1)
    (hdeg : ∀ p ∈ V0, (A.filter (fun L => p ∈ L)).card ≤ n)
    (hA : η * (n : ℝ) ^ 2 ≤ A.card) :
    ∃ V0' ⊆ V0, ∃ A1 ⊆ A, η / 2 * (n : ℝ) ≤ V0'.card ∧ η / 2 * (n : ℝ) ^ 2 ≤ A1.card ∧
      (∀ L ∈ A1, (V0'.filter (fun p => p ∈ L)).card = 1) ∧
      ∀ p ∈ V0', η / 2 * (n : ℝ) ≤ (A1.filter (fun L => p ∈ L)).card := by
  set V0' := V0.filter (fun p => η / 2 * (n : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) with hV0'
  set A1 := A.filter (fun L => ∃ p ∈ V0', p ∈ L) with hA1def
  have hsub : A ⊆ A1 ∪ (V0 \ V0').biUnion (fun p => A.filter (fun L => p ∈ L)) := by
    intro L hL
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hone L hL]; norm_num : 0 < (V0.filter (fun p => p ∈ L)).card)
    rw [Finset.mem_filter] at hp
    by_cases hpV : p ∈ V0'
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, p, hpV, hp.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hp.1, hpV⟩,
        Finset.mem_filter.mpr ⟨hL, hp.2⟩⟩)
  have h1 : (A.card : ℝ) ≤ A1.card + (V0 \ V0').card * (η / 2 * n) := by
    have := Finset.card_le_card hsub
    have h2 := Finset.card_union_le A1 ((V0 \ V0').biUnion (fun p => A.filter (fun L => p ∈ L)))
    have h3 := Finset.card_biUnion_le (s := V0 \ V0') (t := fun p => A.filter (fun L => p ∈ L))
    have h4 : (∑ p ∈ V0 \ V0', ((A.filter (fun L => p ∈ L)).card : ℝ)) ≤ ∑ p ∈ V0 \ V0', (η / 2 * n) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [Finset.mem_sdiff, hV0', Finset.mem_filter] at hp
      push Not at hp
      exact le_of_lt (hp.2 hp.1)
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have h5 : ((A.card : ℕ) : ℝ) ≤ A1.card + ∑ p ∈ V0 \ V0', ((A.filter (fun L => p ∈ L)).card : ℝ) := by
      exact_mod_cast this.trans (h2.trans (Nat.add_le_add_left h3 _))
    linarith
  have hsd : ((V0 \ V0').card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hV0
  have hηn : 0 ≤ η * n := by positivity
  have hA1 : η / 2 * (n : ℝ) ^ 2 ≤ A1.card := by
    nlinarith
  have hdegA1 : ∀ p ∈ V0', A1.filter (fun L => p ∈ L) = A.filter (fun L => p ∈ L) := by
    intro p hp
    ext L
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, p, hp, h'⟩, h'⟩
  refine ⟨V0', Finset.filter_subset _ _, A1, Finset.filter_subset _ _, ?_, hA1, ?_, ?_⟩
  · have hcov : A1 ⊆ V0'.biUnion (fun p => A1.filter (fun L => p ∈ L)) := by
      intro L hL
      obtain ⟨p, hp, hpL⟩ := (Finset.mem_filter.mp hL).2
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hL, hpL⟩⟩
    have h6 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have h7 : ∑ p ∈ V0', (A1.filter (fun L => p ∈ L)).card ≤ ∑ p ∈ V0', n := by
      apply Finset.sum_le_sum
      intro p hp
      rw [hdegA1 p hp]
      exact hdeg p (Finset.mem_filter.mp hp).1
    rw [Finset.sum_const, smul_eq_mul] at h7
    have h8 : (A1.card : ℝ) ≤ V0'.card * n := by exact_mod_cast h6.trans h7
    rcases Nat.eq_zero_or_pos n with hn | hn
    · simp [hn]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
  · intro L hL
    obtain ⟨p, hp, hpL⟩ := (Finset.mem_filter.mp hL).2
    have hle : (V0'.filter (fun p => p ∈ L)).card ≤ 1 := by
      rw [← hone L (Finset.mem_filter.mp hL).1]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have hpos : 0 < (V0'.filter (fun p => p ∈ L)).card :=
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpL⟩⟩
    omega
  · intro p hp
    rw [hdegA1 p hp]
    exact (Finset.mem_filter.mp hp).2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1.H3 := by
  intro hH1 hH2
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1.H3
  intro hx hy K η hη
  obtain ⟨N1, hN1⟩ := hH1 hx hy K (η / 6) (by positivity)
  obtain ⟨N2, hN2⟩ := hH2 hx hy K (η / 6) (by positivity)
  refine ⟨max (max N1 N2) (⌈9 * (K : ℝ) / η ^ 2⌉₊ + 1), ?_⟩
  intro V B hN hVB hnc hBK hBl hwit V0 V1 V2 V3 hsub hdisj h0 h1 h2 h3 A' hA' hL hax hdeg
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hsub
  obtain ⟨d01, d02, d03, d12, d13, d23⟩ := hdisj
  have hNa : N1 ≤ V.card := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : N2 ≤ V.card := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : ⌈9 * (K : ℝ) / η ^ 2⌉₊ + 1 ≤ V.card := le_trans (le_max_right _ _) hN
  have hn1 : (1 : ℝ) ≤ V.card := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hNc
  set Am := A'.filter (fun L => ∃ b ∈ B, b ∈ L) with hAm
  set As := A'.filter (fun L => (∀ b ∈ B, b ∉ L) ∧
          ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
            ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
              p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c]) with hAs
  set Ar := A'.filter (fun L => (∀ b ∈ B, b ∉ L) ∧
          ¬ ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
            ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
              p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c]) with hAr
  have hcov : A' ⊆ Am ∪ As ∪ Ar := by
    intro L hL'
    by_cases hm : ∃ b ∈ B, b ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL', hm⟩))
    · push Not at hm
      by_cases hs : ∃ p ∈ V, ∃ q ∈ V, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
            ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a ≠ b ∧ a ≠ c ∧
              p ∈ line[ℝ, a, b] ∧ q ∈ line[ℝ, a, c]
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL', hm, hs⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL', hm, hs⟩)
  have hcard : (A'.card : ℝ) ≤ Am.card + As.card + Ar.card := by
    have := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast this
  have hV0n : V0.card ≤ V.card := Finset.card_le_card hs0
  have hV1n : V1.card ≤ V.card := Finset.card_le_card hs1
  have hdeg0 : ∀ A0 ⊆ A', ∀ p ∈ V0, (A0.filter (fun L => p ∈ L)).card ≤ V.card :=
    fun A0 hA0 p hp => (deg_le_of_disjoint (S := (V : Set ℝ²)) hp d01
      (fun L hL0 => ⟨(hL L (hA0 hL0)).1, (hL L (hA0 hL0)).2.2.1⟩)).trans hV1n
  have key : ∀ A0 ⊆ A', η / 3 * (V.card : ℝ) ^ 2 ≤ A0.card →
      ∃ V0' ⊆ V0, ∃ A1 ⊆ A0, η / 6 * (V.card : ℝ) ≤ V0'.card ∧
        η / 6 * (V.card : ℝ) ^ 2 ≤ A1.card ∧
        (∀ L ∈ A1, (V0'.filter (fun p => p ∈ L)).card = 1) ∧
        ∀ p ∈ V0', η / 6 * (V.card : ℝ) ≤ (A1.filter (fun L => p ∈ L)).card := by
    intro A0 hA0 hc
    have := regularize (η / 3) (by positivity) V.card V0 A0 hV0n
      (fun L hL0 => (hL L (hA0 hL0)).2.1) (hdeg0 A0 hA0) hc
    have e : η / 3 / 2 = η / 6 := by ring
    rw [e] at this
    exact this
  have hηn : 0 ≤ η * (V.card : ℝ) := by positivity
  have hsix : η / 6 * (V.card : ℝ) ≤ η * V.card := by linarith
  rcases (by
      by_contra hcon
      push Not at hcon
      linarith [hcon.1, hcon.2.1, hcon.2.2] :
      η / 3 * (V.card : ℝ) ^ 2 ≤ Am.card ∨ η / 3 * (V.card : ℝ) ^ 2 ≤ As.card ∨
        η / 3 * (V.card : ℝ) ^ 2 ≤ Ar.card) with hm | hs | hr
  · -- lines through a point of B: at most |B| |V0| of them
    have hle := meets_card_le (S := (V : Set ℝ²)) (V0 := V0) (B := B) (A := Am)
      (Finset.disjoint_of_subset_left hs0 hVB)
      (fun L hLm => ⟨(hL L (Finset.mem_filter.mp hLm).1).1, (hL L (Finset.mem_filter.mp hLm).1).2.1,
        (Finset.mem_filter.mp hLm).2⟩)
    have hle' : (Am.card : ℝ) ≤ B.card * V.card := by
      have := hle.trans (Nat.mul_le_mul_left B.card hV0n)
      exact_mod_cast this
    have hnpos : (0 : ℝ) < V.card := by linarith
    have hB : η / 3 * (V.card : ℝ) ≤ B.card := by
      have : η / 3 * (V.card : ℝ) * V.card ≤ B.card * V.card := by nlinarith
      exact le_of_mul_le_mul_right this hnpos
    have hBK' : ((B.card : ℝ)) ^ 2 ≤ K * V.card := by exact_mod_cast hBK
    have hsq : (η / 3 * (V.card : ℝ)) ^ 2 ≤ K * V.card := by
      have h0' : 0 ≤ η / 3 * (V.card : ℝ) := by positivity
      nlinarith
    have hceil : 9 * (K : ℝ) / η ^ 2 < V.card := by
      have h1' := Nat.le_ceil (9 * (K : ℝ) / η ^ 2)
      have h2' : ((⌈9 * (K : ℝ) / η ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ V.card := by exact_mod_cast hNc
      push_cast at h2'
      linarith
    have hη2 : 0 < η ^ 2 := by positivity
    rw [div_lt_iff₀ hη2] at hceil
    have : η ^ 2 * (V.card : ℝ) ≤ 9 * K := by
      have : (η / 3 * (V.card : ℝ)) ^ 2 = (η ^ 2 * V.card / 9) * V.card := by ring
      rw [this] at hsq
      have := le_of_mul_le_mul_right hsq hnpos
      linarith
    nlinarith
  · obtain ⟨V0', hV0', A1, hA1, c0, cA, cone, cdeg⟩ := key As (Finset.filter_subset _ _) hs
    have hA1' : A1 ⊆ A' := hA1.trans (Finset.filter_subset _ _)
    exact hN1 V B hNa hVB hnc hBK hBl hwit V0' V1 V2 V3 ⟨hV0'.trans hs0, hs1, hs2, hs3⟩
      ⟨Finset.disjoint_of_subset_left hV0' d01, Finset.disjoint_of_subset_left hV0' d02,
        Finset.disjoint_of_subset_left hV0' d03, d12, d13, d23⟩
      c0 (hsix.trans h1) (hsix.trans h2) (hsix.trans h3) A1 cA
      (fun L hL1 => ⟨(hL L (hA1' hL1)).1, cone L hL1, (hL L (hA1' hL1)).2.2.1,
        (hL L (hA1' hL1)).2.2.2.1, (hL L (hA1' hL1)).2.2.2.2⟩)
      (fun L hL1 => (Finset.mem_filter.mp (hA1 hL1)).2)
      (fun L hL1 => hax L (hA1' hL1)) cdeg
  · obtain ⟨V0', hV0', A1, hA1, c0, cA, cone, cdeg⟩ := key Ar (Finset.filter_subset _ _) hr
    have hA1' : A1 ⊆ A' := hA1.trans (Finset.filter_subset _ _)
    exact hN2 V B hNb hVB hnc hBK hBl hwit V0' V1 V2 V3 ⟨hV0'.trans hs0, hs1, hs2, hs3⟩
      ⟨Finset.disjoint_of_subset_left hV0' d01, Finset.disjoint_of_subset_left hV0' d02,
        Finset.disjoint_of_subset_left hV0' d03, d12, d13, d23⟩
      c0 (hsix.trans h1) (hsix.trans h2) (hsix.trans h3) A1 cA
      (fun L hL1 => ⟨(hL L (hA1' hL1)).1, cone L hL1, (hL L (hA1' hL1)).2.2.1,
        (hL L (hA1' hL1)).2.2.2.1, (hL L (hA1' hL1)).2.2.2.2⟩)
      (fun L hL1 => (Finset.mem_filter.mp (hA1 hL1)).2)
      (fun L hL1 => hax L (hA1' hL1)) cdeg

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R2
