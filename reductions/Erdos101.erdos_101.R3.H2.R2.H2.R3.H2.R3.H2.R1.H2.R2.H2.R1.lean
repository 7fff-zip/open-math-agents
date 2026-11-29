import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2

/-!
# Reduction of Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2

For any witness `(U, L)` with `N ≤ T.card` (`5 ≤ T.card`, `64 * s ^ 2 * C + 1 ≤ T.card`):
1. `Disjoint U B` (every `p ∈ U` lies on some `l ∈ L`, which avoids `B`).
2. `∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card`, `U.card * T.card ≤ 16 * s * L.card`,
   `12 * L.card ≤ U.card * (U.card - 1)`, and `3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1))`.
3. By `NonCollinearFor 5 (T : Set ℝ²)`, every `l ∈ L` lies in `linesWithPointsFor 4 (T : Set ℝ²)`;
   combining Melchior's premise with `B.card * T.card = o(T.card ^ 2)` yields
   `T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard`.
4. Splits on `2 * U.card ≤ T.card` (`H1`, closing `4 ≤ s ≤ 12` unconditionally to force `13 ≤ s`)
   vs `T.card < 2 * U.card` (`H2`, forcing `2 * B.card < T.card`).
-/

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R3.H2.R1.H2.R2.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1

open EuclideanGeometry Finset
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

private lemma twelve_mul_four_le (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * (U.card - 1) := by
  have hfin := linesWithPointsFor_finite 4 U
  let Ls := hfin.toFinset
  have hncard : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = Ls.card := by
    rw [← Set.ncard_coe_finset]; simp [Ls]
  have hoff : U.offDiag.card = U.card * (U.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hncard, ← hoff]
  have hbi : (Ls.biUnion (fun L => (U.filter (fun p => p ∈ L)).offDiag)) ⊆ U.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨L, _, hmem⟩
    rw [Finset.mem_offDiag] at hmem ⊢
    exact ⟨(Finset.mem_filter.mp hmem.1).1, (Finset.mem_filter.mp hmem.2.1).1, hmem.2.2⟩
  have hdisj : (Ls : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (U.filter (fun p => p ∈ L)).offDiag) := by
    intro L₁ hL₁ L₂ hL₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro xy h1 h2
    rw [Finset.mem_offDiag] at h1 h2
    rcases (hfin.mem_toFinset.mp hL₁).1 with ⟨p₁, _, q₁, _, hpq₁, he₁⟩
    rcases (hfin.mem_toFinset.mp hL₂).1 with ⟨p₂, _, q₂, _, hpq₂, he₂⟩
    have e1 := line_eq_of_mem_mem hpq₁ he₁ h1.2.2
      (Finset.mem_filter.mp h1.1).2 (Finset.mem_filter.mp h1.2.1).2
    have e2 := line_eq_of_mem_mem hpq₂ he₂ h1.2.2
      (Finset.mem_filter.mp h2.1).2 (Finset.mem_filter.mp h2.2.1).2
    exact hne (e1.symm.trans e2)
  have hcard : (Ls.biUnion (fun L => (U.filter (fun p => p ∈ L)).offDiag)).card = 12 * Ls.card := by
    rw [Finset.card_biUnion hdisj]
    have h12 : ∀ L ∈ Ls, ((U.filter (fun p => p ∈ L)).offDiag).card = 12 := by
      intro L hL
      rw [Finset.offDiag_card, linesWithPointsFor_filter_card (hfin.mem_toFinset.mp hL)]
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← hcard]
  exact Finset.card_le_card hbi

private lemma incidence_sum_eq_four_mul {U : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL4 : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card := by
  have h1 : ∑ p ∈ U, (L.filter (p ∈ ·)).card = ∑ p ∈ U, ∑ l ∈ L, (if p ∈ l then 1 else 0) :=
    Finset.sum_congr rfl (fun p _ => Finset.card_filter _ _)
  have h2 : ∑ l ∈ L, ∑ p ∈ U, (if p ∈ l then 1 else 0) = 4 * L.card := by
    have hline : ∀ l ∈ L, ∑ p ∈ U, (if p ∈ l then 1 else 0) = 4 := fun l hl => by
      rw [← Finset.card_filter]; exact linesWithPointsFor_filter_card (hL4 l hl)
    rw [Finset.sum_congr rfl hline, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [h1, Finset.sum_comm, h2]

private lemma mem_four_T_of_mem_four_U {T U : Finset ℝ²} {l : AffineSubspace ℝ ℝ²}
    (hUT : U ⊆ T) (hnc : NonCollinearFor 5 (T : Set ℝ²))
    (hl : l ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    l ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
  rcases hl.1 with ⟨p, hpU, q, hqU, hpq, he⟩
  refine ⟨⟨p, hUT hpU, q, hUT hqU, hpq, he⟩, ?_⟩
  have hno_extra : ∀ x ∈ T, x ∈ l → x ∈ U := by
    intro x hxT hxl
    by_contra hxU
    let W : Finset ℝ² := insert x (U.filter (fun y => y ∈ l))
    have hWsub : (W : Set ℝ²) ⊆ (T : Set ℝ²) := by
      intro y hy
      simp only [W, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨hyU, _⟩
      · exact hxT
      · exact hUT hyU
    have hx_not_f : x ∉ U.filter (fun y => y ∈ l) := fun h => hxU (Finset.mem_filter.mp h).1
    have hW5 : W.card = 5 := by
      rw [Finset.card_insert_of_notMem hx_not_f, linesWithPointsFor_filter_card hl]
    have hlcol : Collinear ℝ (l : Set ℝ²) := by
      rw [← he, collinear_iff_of_mem (left_mem_affineSpan_pair ℝ p q)]
      refine ⟨q -ᵥ p, fun y hy => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    have hWcol : Collinear ℝ (W : Set ℝ²) := hlcol.subset (by
      intro y hy
      simp only [W, Finset.mem_coe, Finset.mem_insert, Finset.mem_filter] at hy
      rcases hy with rfl | ⟨_, hyl⟩
      · exact hxl
      · exact hyl)
    exact hnc (W : Set ℝ²) hWsub W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol
  have hfeq : T.filter (fun y => y ∈ l) = U.filter (fun y => y ∈ l) := by
    ext y
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hyT, hyl⟩ => ⟨hno_extra y hyT hyl, hyl⟩, fun ⟨hyU, hyl⟩ => ⟨hUT hyU, hyl⟩⟩
  have hset : ((l : Set ℝ²) ∩ (T : Set ℝ²)) = ((T.filter (fun y => y ∈ l) : Finset ℝ²) : Set ℝ²) := by
    ext y; simp [and_comm]
  rw [hset, Set.ncard_coe_finset, hfeq, linesWithPointsFor_filter_card hl]

private lemma ordinary_lines_sdiff_bound {s C : ℕ} {T B : Finset ℝ²}
    (hBC : B.card ^ 2 ≤ C * T.card)
    (hTbig : 64 * s ^ 2 * C + 1 ≤ T.card)
    (h2T : T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard) :
    T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
  let V := T \ B
  have hfinT := linesWithPointsFor_finite 2 T
  have hfinV := linesWithPointsFor_finite 2 V
  let L2T := hfinT.toFinset
  let L2V := hfinV.toFinset
  let LB := (B ×ˢ T).image (fun xy => line[ℝ, xy.1, xy.2])
  have hsub : L2T ⊆ L2V ∪ LB := by
    intro L hL
    have hL2 := hfinT.mem_toFinset.mp hL
    rcases hL2.1 with ⟨p, hpT, q, hqT, hpq, he⟩
    have hpL : p ∈ L := he ▸ left_mem_affineSpan_pair ℝ p q
    have hqL : q ∈ L := he ▸ right_mem_affineSpan_pair ℝ p q
    rw [Finset.mem_union]
    by_cases hpB : p ∈ B
    · right
      exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hpB, hqT⟩, he⟩
    · by_cases hqB : q ∈ B
      · right
        refine Finset.mem_image.mpr ⟨(q, p), Finset.mem_product.mpr ⟨hqB, hpT⟩, ?_⟩
        rw [Set.pair_comm] at he; exact he
      · left
        rw [hfinV.mem_toFinset]
        have hpV : p ∈ V := Finset.mem_sdiff.mpr ⟨hpT, hpB⟩
        have hqV : q ∈ V := Finset.mem_sdiff.mpr ⟨hqT, hqB⟩
        refine ⟨⟨p, hpV, q, hqV, hpq, he⟩, ?_⟩
        have hTcard : (T.filter (fun x => x ∈ L)).card = 2 := linesWithPointsFor_filter_card hL2
        have hpair : ({p, q} : Finset ℝ²) ⊆ T.filter (fun x => x ∈ L) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hpT, hpL⟩
          · exact Finset.mem_filter.mpr ⟨hqT, hqL⟩
        have heq_T : T.filter (fun x => x ∈ L) = {p, q} :=
          (Finset.eq_of_subset_of_card_le hpair (by simp [hpq, hTcard])).symm
        have heq_V : V.filter (fun x => x ∈ L) = {p, q} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxV, hxL⟩
            have hxT : x ∈ T.filter (fun y => y ∈ L) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxV).1, hxL⟩
            rw [heq_T, Finset.mem_insert, Finset.mem_singleton] at hxT
            exact hxT
          · rintro (rfl | rfl)
            · exact ⟨hpV, hpL⟩
            · exact ⟨hqV, hqL⟩
        have hset : ((L : Set ℝ²) ∩ (V : Set ℝ²)) = ((V.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
          ext x; simp [and_comm]
        rw [hset, Set.ncard_coe_finset, heq_V, Finset.card_pair hpq]
  have hncT : (linesWithPointsFor 2 (T : Set ℝ²)).ncard = L2T.card := by
    rw [← Set.ncard_coe_finset]; simp [L2T]
  have hncV : (linesWithPointsFor 2 (V : Set ℝ²)).ncard = L2V.card := by
    rw [← Set.ncard_coe_finset]; simp [L2V]
  have hLB : LB.card ≤ B.card * T.card :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  have hle : L2T.card ≤ L2V.card + B.card * T.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le L2V LB).trans (Nat.add_le_add_left hLB _))
  have hBT_lt : 8 * s * B.card < T.card := by
    have hsq : (8 * s * B.card) ^ 2 < T.card ^ 2 := by
      calc (8 * s * B.card) ^ 2 = 64 * s ^ 2 * B.card ^ 2 := by ring
        _ ≤ 64 * s ^ 2 * (C * T.card) := Nat.mul_le_mul_left _ hBC
        _ = (64 * s ^ 2 * C) * T.card := by ring
        _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = T.card ^ 2 := by ring
    nlinarith
  have hprod_lt : 8 * s * (B.card * T.card) < T.card ^ 2 := by
    calc 8 * s * (B.card * T.card) = (8 * s * B.card) * T.card := by ring
      _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right hBT_lt (by omega)
      _ = T.card ^ 2 := by ring
  rw [hncT] at h2T
  rw [hncV]
  nlinarith

/-- Sparse-`U` half (`2 * U.card ≤ T.card`), closing `4 ≤ s ≤ 12` unconditionally (`13 ≤ s`). -/
def H1 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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
    T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ 2 * U.card ≤ T.card ∧
      3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧ U.card * T.card ≤ 16 * s * L.card ∧
      ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card ∧
      T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

/-- Dense-`U` half (`T.card < 2 * U.card`), forcing `2 * B.card < T.card`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 4 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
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
    T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
    ¬ ∃ (U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      U ⊆ T ∧ Disjoint U B ∧ T.card < 2 * U.card ∧ 2 * B.card < T.card ∧
      3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧ U.card * T.card ≤ 16 * s * L.card ∧
      ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card ∧
      T.card ≤ 4 * s * U.card ∧ T.card ^ 2 ≤ 4 * s * L.card ∧
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) ∧
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2.H2 := by
  intro h1 h2 s C hs
  obtain ⟨N₂, hN₂⟩ := h2 s C hs
  let M0 : ℕ := max 5 (64 * s ^ 2 * C + 1)
  have hcore : ∀ (T B U : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)),
      M0 ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      U ⊆ T → T.card ≤ 4 * s * U.card → T.card ^ 2 ≤ 4 * s * L.card →
      (∀ l ∈ L, l ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧ ∀ b ∈ B, b ∉ l) →
      (∀ p ∈ U, T.card ≤ 4 * s * (L.filter (p ∈ ·)).card) →
      Disjoint U B ∧
      ∑ p ∈ U, (L.filter (p ∈ ·)).card = 4 * L.card ∧
      U.card * T.card ≤ 16 * s * L.card ∧
      3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) ∧
      T.card ^ 2 ≤ 8 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
    intro T B U L hTM hnc hmel _ hBC hUT _ hLcard hL4 hdeg
    have hT5 : 5 ≤ T.card := le_trans (le_max_left _ _) hTM
    have hTbig : 64 * s ^ 2 * C + 1 ≤ T.card := le_trans (le_max_right _ _) hTM
    have hdisj : Disjoint U B := by
      rw [Finset.disjoint_left]
      intro p hpU hpB
      have hpos : 0 < (L.filter (p ∈ ·)).card := by
        have hd := hdeg p hpU
        by_contra h0
        have hz : (L.filter (p ∈ ·)).card = 0 := by omega
        rw [hz, mul_zero] at hd
        omega
      obtain ⟨l, hl⟩ := Finset.card_pos.mp hpos
      obtain ⟨hlL, hpl⟩ := Finset.mem_filter.mp hl
      exact (hL4 l hlL).2 p hpB hpl
    have hinc := incidence_sum_eq_four_mul (fun l hl => (hL4 l hl).1)
    have hUT_le : U.card * T.card ≤ 16 * s * L.card := by
      have hsum : ∑ _p ∈ U, T.card ≤ ∑ p ∈ U, 4 * s * (L.filter (p ∈ ·)).card :=
        Finset.sum_le_sum hdeg
      rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hinc] at hsum
      linarith
    have hfinU := linesWithPointsFor_finite 4 U
    have hL_le_U : L.card ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
      have hncU : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = hfinU.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      rw [hncU]
      exact Finset.card_le_card (fun l hl => hfinU.mem_toFinset.mpr (hL4 l hl).1)
    have h12 : 12 * L.card ≤ U.card * (U.card - 1) :=
      (Nat.mul_le_mul_left 12 hL_le_U).trans (twelve_mul_four_le U)
    have h3T : 3 * T.card ^ 2 ≤ s * (U.card * (U.card - 1)) := by
      have h1 : 3 * T.card ^ 2 ≤ s * (12 * L.card) := by nlinarith
      exact h1.trans (Nat.mul_le_mul_left s h12)
    have hfinT := linesWithPointsFor_finite 4 T
    have hL_le_T : L.card ≤ (linesWithPointsFor 4 (T : Set ℝ²)).ncard := by
      have hncT : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = hfinT.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      rw [hncT]
      exact Finset.card_le_card (fun l hl => hfinT.mem_toFinset.mpr
        (mem_four_T_of_mem_four_U hUT hnc (hL4 l hl).1))
    have h2T : T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
      hLcard.trans (Nat.mul_le_mul_left (4 * s) (hL_le_T.trans (hmel hT5)))
    have h2V := ordinary_lines_sdiff_bound hBC hTbig h2T
    exact ⟨hdisj, hinc, hUT_le, h3T, h2V⟩
  by_cases hs13 : 13 ≤ s
  · obtain ⟨N₁, hN₁⟩ := h1 s C hs13
    refine ⟨max (max N₁ N₂) M0, ?_⟩
    intro T B hT hnc hmel hBT hBC hgen hclos ⟨U, L, hUT, hUcard, hLcard, hL4, hdeg⟩
    obtain ⟨hdisj, hinc, hUT_le, h3T, h2V⟩ :=
      hcore T B U L (le_trans (le_max_right _ _) hT) hnc hmel hBT hBC hUT hUcard hLcard hL4 hdeg
    by_cases h2U : 2 * U.card ≤ T.card
    · exact hN₁ T B (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
        hnc hBT hBC hgen hclos h2V ⟨U, L, hUT, hdisj, h2U, h3T, hUT_le, hinc, hUcard, hLcard, hL4, hdeg⟩
    · have h2B : 2 * B.card < T.card := by
        have hsum : U.card + B.card ≤ T.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hUT hBT)
        omega
      exact hN₂ T B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
        hnc hBT hBC hgen hclos h2V ⟨U, L, hUT, hdisj, by omega, h2B, h3T, hUT_le, hinc, hUcard, hLcard, hL4, hdeg⟩
  · refine ⟨max N₂ M0, ?_⟩
    intro T B hT hnc hmel hBT hBC hgen hclos ⟨U, L, hUT, hUcard, hLcard, hL4, hdeg⟩
    obtain ⟨hdisj, hinc, hUT_le, h3T, h2V⟩ :=
      hcore T B U L (le_trans (le_max_right _ _) hT) hnc hmel hBT hBC hUT hUcard hLcard hL4 hdeg
    by_cases h2U : 2 * U.card ≤ T.card
    · have hT5 : 5 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      have hUpos : 1 ≤ U.card := by
        by_contra h0
        have : U.card = 0 := by omega
        rw [this, mul_zero] at hUcard
        omega
      have hlt : U.card * (U.card - 1) < U.card ^ 2 := by
        have : U.card * (U.card - 1) + U.card = U.card ^ 2 := by
          have h1 : U.card * (U.card - 1) + U.card * 1 = U.card * ((U.card - 1) + 1) :=
            (Nat.mul_add _ _ _).symm
          rw [mul_one, Nat.sub_add_cancel hUpos, ← sq] at h1
          exact h1
        omega
      have hs12 : s ≤ 12 := by omega
      have h4U : 4 * U.card ^ 2 ≤ T.card ^ 2 := by nlinarith
      have h12U : 12 * U.card ^ 2 ≤ s * (U.card * (U.card - 1)) := by nlinarith
      have hle : s * (U.card * (U.card - 1)) ≤ 12 * (U.card * (U.card - 1)) :=
        Nat.mul_le_mul_right _ hs12
      nlinarith
    · have h2B : 2 * B.card < T.card := by
        have hsum : U.card + B.card ≤ T.card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hUT hBT)
        omega
      exact hN₂ T B (le_trans (le_max_left _ _) hT)
        hnc hBT hBC hgen hclos h2V ⟨U, L, hUT, hdisj, by omega, h2B, h3T, hUT_le, hinc, hUcard, hLcard, hL4, hdeg⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R1_H2_R2_H2_R1
