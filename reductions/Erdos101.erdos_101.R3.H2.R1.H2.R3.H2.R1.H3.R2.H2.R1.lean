import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2

/-!
# Reduction of Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R2.H2

We prove four unconditional structural consequences and split the remaining refutation by the
size of the anchor set `B`:
1. `7 * η < 1`: every `L ∈ A'` is uniquely determined by its single points in `V0` and `V1`, so
   `A'.card ≤ V0.card * V1.card`, while `V0.card + V1.card ≤ (1 - 2 * η) * V.card` by
   disjointness; AM-GM gives `4 * η ≤ (1 - 2 * η) ^ 2`, closing `1 / 7 ≤ η`.
2. `2 * V.card ≤ B.card * (B.card - 1)` and `3 ≤ K`: double-counting incidences between `V` and
   `B.offDiag` gives `4 * V.card ≤ 2 * (B.card * (B.card - 1))`, closing `K ≤ 2`.
3. `(η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard`: by
   `NonCollinearFor 5 (V ∪ B)`, every `L ∈ A'` lies in `linesWithPointsFor 4 (V ∪ B)`.
   Melchior's premise bounds `A'.card ≤ |L₂(V ∪ B)|`, and ordinary lines meeting `B` number
   at most `B.card * (V ∪ B).card = o(V.card ^ 2)`.
4. Splits into `H1` (`B.card ^ 2 ≤ 4 * V.card`, `3 ≤ K`) and
   `H2` (`4 * V.card < B.card ^ 2 ≤ K * V.card`, `5 ≤ K`).
-/

-- Reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R2.H2.R1 of step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1

open EuclideanGeometry
open scoped Classical

private lemma linesWithPointsFor_finite (k : ℕ) (T : Finset ℝ²) :
    (linesWithPointsFor k (T : Set ℝ²)).Finite := by
  apply (T.finite_toSet.image2 (fun p q => line[ℝ, p, q]) T.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma linesWithPointsFor_filter_card {k : ℕ} {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor k (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = k := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_eq_of_mem_mem {p q x y : ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hpq : p ≠ q) (hL : line[ℝ, p, q] = L)
    (hxy : x ≠ y) (hx : x ∈ L) (hy : y ∈ L) :
    line[ℝ, x, y] = L := by
  have hle : line[ℝ, x, y] ≤ L := affineSpan_le.mpr (by
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl <;> assumption)
  have hdir_le : (line[ℝ, x, y]).direction ≤ L.direction :=
    AffineSubspace.direction_le hle
  have hfin1 : Module.finrank ℝ (line[ℝ, x, y]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  have hfin2 : Module.finrank ℝ L.direction = 1 := by
    rw [← hL, direction_affineSpan, vectorSpan_pair]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq)
  have hdir_eq : (line[ℝ, x, y]).direction = L.direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by omega)
  exact AffineSubspace.ext_of_direction_eq hdir_eq ⟨x, left_mem_affineSpan_pair ℝ x y, hx⟩

private lemma seven_mul_eta_lt_one {η : ℝ} (hη : 0 < η)
    {V V0 V1 V2 V3 : Finset ℝ²} (hVpos : 1 ≤ V.card)
    (hsub : V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V)
    (hdisj : Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3)
    (h0 : η * (V.card : ℝ) ≤ V0.card) (h1 : η * (V.card : ℝ) ≤ V1.card)
    (h2 : η * (V.card : ℝ) ≤ V2.card) (h3 : η * (V.card : ℝ) ≤ V3.card)
    {A' : Finset (AffineSubspace ℝ ℝ²)} (hA' : η * (V.card : ℝ) ^ 2 ≤ A'.card)
    (hA'4 : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1) :
    7 * η < 1 := by
  have hA'_sub : A' ⊆ (V0 ×ˢ V1).image (fun xy => line[ℝ, xy.1, xy.2]) := by
    intro L hL
    obtain ⟨hL4, hL0, hL1, _, _⟩ := hA'4 L hL
    rcases hL4.1 with ⟨p, _, q, _, hpq, he⟩
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hL0
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hL1
    have hx' : x ∈ V0.filter (fun z => z ∈ L) := by rw [hx]; exact Finset.mem_singleton_self x
    have hy' : y ∈ V1.filter (fun z => z ∈ L) := by rw [hy]; exact Finset.mem_singleton_self y
    obtain ⟨hx0, hxL⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hy1, hyL⟩ := Finset.mem_filter.mp hy'
    have hxy : x ≠ y := fun h => Finset.disjoint_left.mp hdisj.1 hx0 (h ▸ hy1)
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx0, hy1⟩,
      line_eq_of_mem_mem hpq he hxy hxL hyL⟩
  have hA'_le : A'.card ≤ V0.card * V1.card :=
    (Finset.card_le_card hA'_sub).trans (Finset.card_image_le.trans (by rw [Finset.card_product]))
  have hsum_le : V0.card + V1.card + V2.card + V3.card ≤ V.card := by
    have h01 : (V0 ∪ V1).card = V0.card + V1.card := Finset.card_union_of_disjoint hdisj.1
    have h012 : ((V0 ∪ V1) ∪ V2).card = (V0 ∪ V1).card + V2.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj.2.1, hdisj.2.2.2.1⟩)
    have h0123 : (((V0 ∪ V1) ∪ V2) ∪ V3).card = ((V0 ∪ V1) ∪ V2).card + V3.card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj.2.2.1, hdisj.2.2.2.2.1⟩, hdisj.2.2.2.2.2⟩)
    have hu : (((V0 ∪ V1) ∪ V2) ∪ V3) ⊆ V :=
      Finset.union_subset (Finset.union_subset (Finset.union_subset hsub.1 hsub.2.1) hsub.2.2.1)
        hsub.2.2.2
    have := Finset.card_le_card hu
    omega
  have hn_pos : (0 : ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have hsum_R : (V0.card : ℝ) + V1.card + V2.card + V3.card ≤ V.card := by exact_mod_cast hsum_le
  have hA'_R : (A'.card : ℝ) ≤ (V0.card : ℝ) * V1.card := by exact_mod_cast hA'_le
  have h4η : 4 * η ≤ 1 := by nlinarith
  have hquad : 4 * η ≤ (1 - 2 * η) ^ 2 := by
    have hab : (V0.card : ℝ) + V1.card ≤ (1 - 2 * η) * V.card := by linarith
    have h4ab : 4 * ((V0.card : ℝ) * V1.card) ≤ ((V0.card : ℝ) + V1.card) ^ 2 := by
      nlinarith [sq_nonneg ((V0.card : ℝ) - V1.card)]
    have hsq : ((V0.card : ℝ) + V1.card) ^ 2 ≤ ((1 - 2 * η) * V.card) ^ 2 := by
      have h0le : (0 : ℝ) ≤ (V0.card : ℝ) + V1.card := by positivity
      nlinarith
    have hfin : 4 * η * (V.card : ℝ) ^ 2 ≤ (1 - 2 * η) ^ 2 * (V.card : ℝ) ^ 2 := by nlinarith
    have hn2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    nlinarith
  by_contra h7
  push Not at h7
  have hprod : (4 * η - 1) * (7 * η - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  nlinarith

private lemma two_V_le_B_offDiag {V B : Finset ℝ²}
    (hcap : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2)
    (hgen : ∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    2 * V.card ≤ B.card * (B.card - 1) := by
  have hdeg_low : ∀ p ∈ V, 4 ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, _, hpab, hpcd⟩ := hgen p hp
    let S4 : Finset (ℝ² × ℝ²) := {(a, b), (b, a), (c, d), (d, c)}
    have hsub : S4 ⊆ B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2]) := by
      intro xy hxy
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hxy
      rw [Finset.mem_filter, Finset.mem_offDiag]
      rcases hxy with rfl | rfl | rfl | rfl
      · exact ⟨⟨ha, hb, hab⟩, hpab⟩
      · exact ⟨⟨hb, ha, hab.symm⟩, by rwa [Set.pair_comm]⟩
      · exact ⟨⟨hc, hd, hcd⟩, hpcd⟩
      · exact ⟨⟨hd, hc, hcd.symm⟩, by rwa [Set.pair_comm]⟩
    have hcard4 : S4.card = 4 := by
      simp [S4, hab, hac, had, hbc, hbd, hcd, hab.symm, hcd.symm]
    rw [← hcard4]
    exact Finset.card_le_card hsub
  have hsum_low : 4 * V.card ≤ ∑ p ∈ V, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card := by
    have := Finset.sum_le_sum hdeg_low
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using this
  have hswap : ∑ p ∈ V, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card =
      ∑ ab ∈ B.offDiag, (V.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_up : ∑ ab ∈ B.offDiag, (V.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card ≤
      2 * (B.card * (B.card - 1)) := by
    have hle : ∀ ab ∈ B.offDiag, (V.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card ≤ 2 := by
      intro ab hab
      rw [Finset.mem_offDiag] at hab
      exact hcap ab.1 hab.1 ab.2 hab.2.1 hab.2.2
    have h1 := Finset.sum_le_sum hle
    have hoff : B.offDiag.card = B.card * (B.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    simpa [Finset.sum_const, smul_eq_mul, hoff, Nat.mul_comm] using h1
  omega

private lemma mem_four_union_of_mem_four_V {V B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hdisj : Disjoint V B) (hnc : NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²))
    (hL : L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    L ∈ linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²) := by
  rcases hL.1 with ⟨p, hpV, q, hqV, hpq, he⟩
  refine ⟨⟨p, Finset.mem_union_left B hpV, q, Finset.mem_union_left B hqV, hpq, he⟩, ?_⟩
  have hnoB : ∀ b ∈ B, b ∉ L := by
    intro b hbB hbL
    have hb_not_V : b ∉ V := Finset.disjoint_right.mp hdisj hbB
    let W : Finset ℝ² := insert b (V.filter (fun x => x ∈ L))
    have hWsub : (W : Set ℝ²) ⊆ ((V ∪ B : Finset ℝ²) : Set ℝ²) := by
      intro x hx
      simp only [W, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter, Finset.mem_union] at hx ⊢
      rcases hx with rfl | ⟨hxV, _⟩
      · exact Or.inr hbB
      · exact Or.inl hxV
    have hb_not_f : b ∉ V.filter (fun x => x ∈ L) := fun h => hb_not_V (Finset.mem_filter.mp h).1
    have hW5 : W.card = 5 := by
      rw [Finset.card_insert_of_notMem hb_not_f, linesWithPointsFor_filter_card hL]
    have hLcol : Collinear ℝ (L : Set ℝ²) := by
      rw [← he, collinear_iff_of_mem (left_mem_affineSpan_pair ℝ p q)]
      refine ⟨q -ᵥ p, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    have hWcol : Collinear ℝ (W : Set ℝ²) := hLcol.subset (by
      intro x hx
      simp only [W, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at hx
      rcases hx with rfl | ⟨_, hxL⟩
      · exact hbL
      · exact hxL)
    exact hnc (W : Set ℝ²) hWsub W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol
  have hfeq : (V ∪ B).filter (fun x => x ∈ L) = V.filter (fun x => x ∈ L) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxV | hxB, hxL⟩
      · exact ⟨hxV, hxL⟩
      · exact absurd hxL (hnoB x hxB)
    · rintro ⟨hxV, hxL⟩
      exact ⟨Or.inl hxV, hxL⟩
  have hset : ((L : Set ℝ²) ∩ ((V ∪ B : Finset ℝ²) : Set ℝ²)) =
      (((V ∪ B).filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x; simp [and_comm]
  rw [hset, Set.ncard_coe_finset, hfeq, linesWithPointsFor_filter_card hL]

private lemma ordinary_lines_V_bound {K : ℕ} {η : ℝ} (hη : 0 < η)
    {V B : Finset ℝ²} {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hdisj : Disjoint V B) (hnc : NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²))
    (hmel : 5 ≤ (V ∪ B : Finset ℝ²).card →
      (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard ≤
      (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard)
    (hBK : B.card ^ 2 ≤ K * V.card)
    (hA' : η * (V.card : ℝ) ^ 2 ≤ A'.card)
    (hA'4 : ∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hV5 : 5 ≤ V.card)
    (hVbig : (16 * (K : ℝ) + 1) / η ^ 2 ≤ V.card)
    (hVK : K ≤ V.card) :
    (η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard := by
  have hfin4 := linesWithPointsFor_finite 4 (V ∪ B)
  have hfin2VB := linesWithPointsFor_finite 2 (V ∪ B)
  have hfin2V := linesWithPointsFor_finite 2 V
  have hA'sub4 : A' ⊆ hfin4.toFinset := fun L hL =>
    hfin4.mem_toFinset.mpr (mem_four_union_of_mem_four_V hdisj hnc (hA'4 L hL))
  have h4le : A'.card ≤ (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard := by
    have hnc4 : (linesWithPointsFor 4 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard = hfin4.toFinset.card := by
      rw [← Set.ncard_coe_finset]; simp
    rw [hnc4]
    exact Finset.card_le_card hA'sub4
  have hVB5 : 5 ≤ (V ∪ B).card := hV5.trans (Finset.card_le_card Finset.subset_union_left)
  have h2VB_ge : A'.card ≤ (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard :=
    h4le.trans (hmel hVB5)
  let L2VB := hfin2VB.toFinset
  let L2V := hfin2V.toFinset
  let LB := (B ×ˢ (V ∪ B)).image (fun xy => line[ℝ, xy.1, xy.2])
  have hsub2 : L2VB ⊆ L2V ∪ LB := by
    intro L hL
    have hL2 := hfin2VB.mem_toFinset.mp hL
    rcases hL2.1 with ⟨p, hpVB, q, hqVB, hpq, he⟩
    have hpL : p ∈ L := he ▸ left_mem_affineSpan_pair ℝ p q
    have hqL : q ∈ L := he ▸ right_mem_affineSpan_pair ℝ p q
    rw [Finset.mem_union]
    by_cases hpB : p ∈ B
    · right
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpB, hqVB⟩, he⟩
    · by_cases hqB : q ∈ B
      · right
        refine Finset.mem_image.mpr ⟨(q, p), Finset.mem_product.mpr ⟨hqB, hpVB⟩, ?_⟩
        rw [Set.pair_comm] at he; exact he
      · left
        rw [hfin2V.mem_toFinset]
        have hpV : p ∈ V := (Finset.mem_union.mp hpVB).resolve_right hpB
        have hqV : q ∈ V := (Finset.mem_union.mp hqVB).resolve_right hqB
        refine ⟨⟨p, hpV, q, hqV, hpq, he⟩, ?_⟩
        have hTcard : ((V ∪ B).filter (fun x => x ∈ L)).card = 2 :=
          linesWithPointsFor_filter_card hL2
        have hpair : ({p, q} : Finset ℝ²) ⊆ (V ∪ B).filter (fun x => x ∈ L) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hpVB, hpL⟩
          · exact Finset.mem_filter.mpr ⟨hqVB, hqL⟩
        have heq_VB : (V ∪ B).filter (fun x => x ∈ L) = {p, q} :=
          (Finset.eq_of_subset_of_card_le hpair (by simp [hpq, hTcard])).symm
        have heq_V : V.filter (fun x => x ∈ L) = {p, q} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxV, hxL⟩
            have hxVB : x ∈ (V ∪ B).filter (fun y => y ∈ L) :=
              Finset.mem_filter.mpr ⟨Finset.mem_union_left B hxV, hxL⟩
            rw [heq_VB, Finset.mem_insert, Finset.mem_singleton] at hxVB
            exact hxVB
          · rintro (rfl | rfl)
            · exact ⟨hpV, hpL⟩
            · exact ⟨hqV, hqL⟩
        have hset : ((L : Set ℝ²) ∩ (V : Set ℝ²)) =
            ((V.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
          ext x; simp [and_comm]
        rw [hset, Set.ncard_coe_finset, heq_V, Finset.card_pair hpq]
  have hncVB : (linesWithPointsFor 2 ((V ∪ B : Finset ℝ²) : Set ℝ²)).ncard = L2VB.card := by
    rw [← Set.ncard_coe_finset]; simp [L2VB]
  have hncV : (linesWithPointsFor 2 (V : Set ℝ²)).ncard = L2V.card := by
    rw [← Set.ncard_coe_finset]; simp [L2V]
  have hLB : LB.card ≤ B.card * (V ∪ B).card :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  have hVB_le : (V ∪ B).card ≤ 2 * V.card := by
    have hBV : B.card ≤ V.card := by
      have : B.card ^ 2 ≤ V.card ^ 2 := by
        calc B.card ^ 2 ≤ K * V.card := hBK
          _ ≤ V.card * V.card := Nat.mul_le_mul_right V.card hVK
          _ = V.card ^ 2 := by ring
      nlinarith
    have := Finset.card_union_le V B
    omega
  have hle_nat : L2VB.card ≤ L2V.card + 2 * B.card * V.card := by
    have h1 := (Finset.card_le_card hsub2).trans (Finset.card_union_le L2V LB)
    have h2 : LB.card ≤ 2 * B.card * V.card := by
      calc LB.card ≤ B.card * (V ∪ B).card := hLB
        _ ≤ B.card * (2 * V.card) := Nat.mul_le_mul_left B.card hVB_le
        _ = 2 * B.card * V.card := by ring
    omega
  have hle_R : (L2VB.card : ℝ) ≤ (L2V.card : ℝ) + 2 * (B.card : ℝ) * (V.card : ℝ) := by
    exact_mod_cast hle_nat
  have hBK_R : (B.card : ℝ) ^ 2 ≤ (K : ℝ) * (V.card : ℝ) := by exact_mod_cast hBK
  have hVpos : (0 : ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have hsmall : 2 * (B.card : ℝ) * (V.card : ℝ) ≤ (η / 2) * (V.card : ℝ) ^ 2 := by
    have hB_le : 4 * (B.card : ℝ) ≤ η * (V.card : ℝ) := by
      have hsq : (4 * (B.card : ℝ)) ^ 2 ≤ (η * (V.card : ℝ)) ^ 2 := by
        have h1 : 16 * (K : ℝ) + 1 ≤ (V.card : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη)).mp hVbig
        nlinarith
      have h0 : (0 : ℝ) ≤ η * (V.card : ℝ) := by positivity
      have h0B : (0 : ℝ) ≤ 4 * (B.card : ℝ) := by positivity
      nlinarith
    nlinarith
  have hA'_R : (A'.card : ℝ) ≤ (L2VB.card : ℝ) := by
    rw [hncVB] at h2VB_ge
    exact_mod_cast h2VB_ge
  rw [hncV]
  linarith

/-- Tight-anchor case (`B.card ^ 2 ≤ 4 * V.card`), with `3 ≤ K`, `7 * η < 1`,
`2 * V.card ≤ B.card * (B.card - 1)`, and `(η / 2) * V.card ^ 2 ≤ |L₂(V)|`. -/
def H1 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 3 ≤ K → 0 < η → 7 * η < 1 → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ 4 * V.card → 2 * V.card ≤ B.card * (B.card - 1) →
    (η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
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
        (∀ L ∈ A', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        False

/-- Large-anchor case (`4 * V.card < B.card ^ 2 ≤ K * V.card`), with `5 ≤ K`, `7 * η < 1`,
and `(η / 2) * V.card ^ 2 ≤ |L₂(V)|`. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 5 ≤ K → 0 < η → 7 * η < 1 → ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    4 * V.card < B.card ^ 2 → B.card ^ 2 ≤ K * V.card →
    (η / 2) * (V.card : ℝ) ^ 2 ≤ (linesWithPointsFor 2 (V : Set ℝ²)).ncard →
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
        (∀ L ∈ A', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
        (∀ p ∈ V0, η * (V.card : ℝ) ≤ (A'.filter (fun L => p ∈ L)).card) →
        False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2.H2 := by
  intro h1 h2 K η hη
  by_cases h7 : 7 * η < 1
  · by_cases hK3 : 3 ≤ K
    · obtain ⟨N₁, hN₁⟩ := h1 K η hK3 hη h7
      let M0 : ℕ := max (max 5 K) (Nat.ceil ((16 * (K : ℝ) + 1) / η ^ 2))
      by_cases hK5 : 5 ≤ K
      · obtain ⟨N₂, hN₂⟩ := h2 K η hK5 hη h7
        refine ⟨max (max N₁ N₂) M0, ?_⟩
        intro V B hV hdisj hnc hmel hBK hcap hgen V0 V1 V2 V3 hsub hdisj4 h0 h1' h2' h3' A' hA' hA'4 hslope hdeg
        have hV5 : 5 ≤ V.card := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hV
        have hVK : K ≤ V.card := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hV
        have hVbig : (16 * (K : ℝ) + 1) / η ^ 2 ≤ V.card := by
          have hceil : Nat.ceil ((16 * (K : ℝ) + 1) / η ^ 2) ≤ V.card :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hV
          exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have h2V_ord := ordinary_lines_V_bound hη hdisj hnc hmel hBK hA'
          (fun L hL => (hA'4 L hL).1) hV5 hVbig hVK
        have h2VB := two_V_le_B_offDiag hcap hgen
        by_cases hB4V : B.card ^ 2 ≤ 4 * V.card
        · exact hN₁ V B (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hV)
            hdisj hnc hB4V h2VB h2V_ord hcap hgen V0 V1 V2 V3 hsub hdisj4 h0 h1' h2' h3' A' hA' hA'4 hslope hdeg
        · exact hN₂ V B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hV)
            hdisj hnc (by omega) hBK h2V_ord hcap hgen V0 V1 V2 V3 hsub hdisj4 h0 h1' h2' h3' A' hA' hA'4 hslope hdeg
      · refine ⟨max N₁ M0, ?_⟩
        intro V B hV hdisj hnc hmel hBK hcap hgen V0 V1 V2 V3 hsub hdisj4 h0 h1' h2' h3' A' hA' hA'4 hslope hdeg
        have hV5 : 5 ≤ V.card := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hV
        have hVK : K ≤ V.card := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hV
        have hVbig : (16 * (K : ℝ) + 1) / η ^ 2 ≤ V.card := by
          have hceil : Nat.ceil ((16 * (K : ℝ) + 1) / η ^ 2) ≤ V.card :=
            le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hV
          exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
        have h2V_ord := ordinary_lines_V_bound hη hdisj hnc hmel hBK hA'
          (fun L hL => (hA'4 L hL).1) hV5 hVbig hVK
        have h2VB := two_V_le_B_offDiag hcap hgen
        have hB4V : B.card ^ 2 ≤ 4 * V.card :=
          hBK.trans (Nat.mul_le_mul_right V.card (by omega))
        exact hN₁ V B (le_trans (le_max_left _ _) hV)
          hdisj hnc hB4V h2VB h2V_ord hcap hgen V0 V1 V2 V3 hsub hdisj4 h0 h1' h2' h3' A' hA' hA'4 hslope hdeg
    · refine ⟨1, ?_⟩
      intro V B hV _ _ _ hBK hcap hgen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have h2VB := two_V_le_B_offDiag hcap hgen
      have hBpos : 1 ≤ B.card := by
        by_contra h0
        have : B.card = 0 := by omega
        rw [this] at h2VB
        omega
      have hlt : B.card * (B.card - 1) < B.card ^ 2 := by
        have : B.card * (B.card - 1) + B.card = B.card ^ 2 := by
          have h1 : B.card * (B.card - 1) + B.card * 1 = B.card * ((B.card - 1) + 1) :=
            (Nat.mul_add _ _ _).symm
          rw [mul_one, Nat.sub_add_cancel hBpos, ← sq] at h1
          exact h1
        omega
      have hK2 : K ≤ 2 := by omega
      have hB_le : B.card ^ 2 ≤ 2 * V.card :=
        hBK.trans (Nat.mul_le_mul_right V.card hK2)
      omega
  · refine ⟨1, ?_⟩
    intro V B hV _ _ _ _ _ _ V0 V1 V2 V3 hsub hdisj4 h0 h1' h2' h3' A' hA' hA'4 _ _
    exact h7 (seven_mul_eta_lt_one hη hV hsub hdisj4 h0 h1' h2' h3' hA' hA'4)

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R1
