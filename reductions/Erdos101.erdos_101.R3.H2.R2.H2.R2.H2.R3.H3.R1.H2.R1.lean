import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1

/-!
# Reduction of Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2

We prove four unconditional structural consequences and split the remaining refutation by the
size of the anchor set `B`:
1. `13 ≤ s`: double-counting ordered pairs on 4-point lines gives
   `12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ T.card * (T.card - 1)`, closing `s ≤ 12`.
2. `T.card ^ 2 ≤ 2 * s * (linesWithPointsFor 2 (U : Set ℝ²)).ncard`: Melchior's premise gives
   `T.card ^ 2 ≤ s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard`; ordinary lines of `T` meeting `B`
   number at most `B.card * T.card = o(T.card ^ 2)` (for `4 * s ^ 2 * C < T.card`), so at least
   half of all ordinary lines of `T` lie wholly inside `U = T \ B`.
3. `3 * T.card ≤ 2 * B.card * (B.card - 1)` and `2 ≤ C`: each `p ∈ U` lies on at least four
   ordered `B`-pairs `(a, b) ∈ B.offDiag`, while each such pair carries at most two points of `U`,
   yielding `2 * U.card ≤ B.card * (B.card - 1)`, which with `3 * T.card ≤ 4 * U.card` closes `C ≤ 1`.
4. Splits the remaining configuration into `H1` (`B.card ^ 2 ≤ 4 * T.card`) and
   `H2` (`4 * T.card < B.card ^ 2`).
-/

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2
-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1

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

private lemma twelve_mul_four_le (T : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ T.card * (T.card - 1) := by
  have hfin := linesWithPointsFor_finite 4 T
  let Ls := hfin.toFinset
  have hncard : (linesWithPointsFor 4 (T : Set ℝ²)).ncard = Ls.card := by
    rw [← Set.ncard_coe_finset]
    simp [Ls]
  have hoff : T.offDiag.card = T.card * (T.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hncard, ← hoff]
  have hbi : (Ls.biUnion (fun L => (T.filter (fun p => p ∈ L)).offDiag)) ⊆ T.offDiag := by
    intro xy hxy
    rcases Finset.mem_biUnion.mp hxy with ⟨L, _, hmem⟩
    rw [Finset.mem_offDiag] at hmem ⊢
    exact ⟨(Finset.mem_filter.mp hmem.1).1, (Finset.mem_filter.mp hmem.2.1).1, hmem.2.2⟩
  have hdisj : (Ls : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint
      (fun L => (T.filter (fun p => p ∈ L)).offDiag) := by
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
  have hcard : (Ls.biUnion (fun L => (T.filter (fun p => p ∈ L)).offDiag)).card = 12 * Ls.card := by
    rw [Finset.card_biUnion hdisj]
    have h12 : ∀ L ∈ Ls, ((T.filter (fun p => p ∈ L)).offDiag).card = 12 := by
      intro L hL
      rw [Finset.offDiag_card, linesWithPointsFor_filter_card (hfin.mem_toFinset.mp hL)]
    rw [Finset.sum_congr rfl h12, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [← hcard]
  exact Finset.card_le_card hbi

private lemma thirteen_le_s {s : ℕ} {T : Finset ℝ²} (hT5 : 5 ≤ T.card)
    (h4 : T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) : 13 ≤ s := by
  have h12 := twelve_mul_four_le T
  have hmul : 12 * T.card ^ 2 ≤ s * (T.card * (T.card - 1)) := by
    have h1 : 12 * T.card ^ 2 ≤ s * (12 * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) := by
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left s h12)
  have hlt : T.card * (T.card - 1) < T.card ^ 2 := by
    have : T.card * (T.card - 1) + T.card = T.card ^ 2 := by
      have h1 : T.card * (T.card - 1) + T.card * 1 = T.card * ((T.card - 1) + 1) :=
        (Nat.mul_add _ _ _).symm
      rw [mul_one, Nat.sub_add_cancel (by omega), ← sq] at h1
      exact h1
    omega
  by_contra hs
  have hs12 : s ≤ 12 := by omega
  have hle : s * (T.card * (T.card - 1)) ≤ 12 * (T.card * (T.card - 1)) :=
    Nat.mul_le_mul_right _ hs12
  nlinarith

private lemma ordinary_lines_U_bound {s C : ℕ} {T B : Finset ℝ²}
    (hBC : B.card ^ 2 ≤ C * T.card)
    (hTbig : 4 * s ^ 2 * C + 1 ≤ T.card)
    (h2T : T.card ^ 2 ≤ s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard) :
    T.card ^ 2 ≤ 2 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
  let U := T \ B
  have hfinT := linesWithPointsFor_finite 2 T
  have hfinU := linesWithPointsFor_finite 2 U
  let L2T := hfinT.toFinset
  let L2U := hfinU.toFinset
  let LB := (B ×ˢ T).image (fun xy => line[ℝ, xy.1, xy.2])
  have hsub : L2T ⊆ L2U ∪ LB := by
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
        rw [Set.pair_comm] at he
        exact he
      · left
        rw [hfinU.mem_toFinset]
        have hpU : p ∈ U := Finset.mem_sdiff.mpr ⟨hpT, hpB⟩
        have hqU : q ∈ U := Finset.mem_sdiff.mpr ⟨hqT, hqB⟩
        refine ⟨⟨p, hpU, q, hqU, hpq, he⟩, ?_⟩
        have hTcard : (T.filter (fun x => x ∈ L)).card = 2 := linesWithPointsFor_filter_card hL2
        have hpair : ({p, q} : Finset ℝ²) ⊆ T.filter (fun x => x ∈ L) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hpT, hpL⟩
          · exact Finset.mem_filter.mpr ⟨hqT, hqL⟩
        have heq_T : T.filter (fun x => x ∈ L) = {p, q} :=
          (Finset.eq_of_subset_of_card_le hpair (by simp [hpq, hTcard])).symm
        have heq_U : U.filter (fun x => x ∈ L) = {p, q} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxU, hxL⟩
            have hxT : x ∈ T.filter (fun y => y ∈ L) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxU).1, hxL⟩
            rw [heq_T, Finset.mem_insert, Finset.mem_singleton] at hxT
            exact hxT
          · rintro (rfl | rfl)
            · exact ⟨hpU, hpL⟩
            · exact ⟨hqU, hqL⟩
        have hset : ((L : Set ℝ²) ∩ (U : Set ℝ²)) = ((U.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
          ext x; simp [and_comm]
        rw [hset, Set.ncard_coe_finset, heq_U, Finset.card_pair hpq]
  have hncT : (linesWithPointsFor 2 (T : Set ℝ²)).ncard = L2T.card := by
    rw [← Set.ncard_coe_finset]; simp [L2T]
  have hncU : (linesWithPointsFor 2 (U : Set ℝ²)).ncard = L2U.card := by
    rw [← Set.ncard_coe_finset]; simp [L2U]
  have hLB : LB.card ≤ B.card * T.card :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  have hle : L2T.card ≤ L2U.card + B.card * T.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le L2U LB).trans (Nat.add_le_add_left hLB _))
  have hBT_lt : 2 * s * B.card < T.card := by
    have hsq : (2 * s * B.card) ^ 2 < T.card ^ 2 := by
      calc (2 * s * B.card) ^ 2 = 4 * s ^ 2 * B.card ^ 2 := by ring
        _ ≤ 4 * s ^ 2 * (C * T.card) := Nat.mul_le_mul_left _ hBC
        _ = (4 * s ^ 2 * C) * T.card := by ring
        _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ = T.card ^ 2 := by ring
    nlinarith
  have hprod_lt : 2 * s * (B.card * T.card) < T.card ^ 2 := by
    calc 2 * s * (B.card * T.card) = (2 * s * B.card) * T.card := by ring
      _ < T.card * T.card := Nat.mul_lt_mul_of_pos_right hBT_lt (by omega)
      _ = T.card ^ 2 := by ring
  rw [hncT] at h2T
  rw [hncU]
  nlinarith

private lemma three_T_le_two_B_offDiag {T B : Finset ℝ²}
    (h3T : 3 * T.card ≤ 4 * (T \ B).card)
    (hcap : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2)
    (hgen : ∀ p ∈ T \ B, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) :
    3 * T.card ≤ 2 * (B.card * (B.card - 1)) := by
  let U := T \ B
  have hdeg_low : ∀ p ∈ U, 4 ≤ (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card := by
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
  have hsum_low : 4 * U.card ≤ ∑ p ∈ U, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card := by
    have := Finset.sum_le_sum hdeg_low
    simpa [Finset.sum_const, smul_eq_mul, Nat.mul_comm] using this
  have hswap : ∑ p ∈ U, (B.offDiag.filter (fun ab => p ∈ line[ℝ, ab.1, ab.2])).card =
      ∑ ab ∈ B.offDiag, (U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_up : ∑ ab ∈ B.offDiag, (U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card ≤
      2 * (B.card * (B.card - 1)) := by
    have hle : ∀ ab ∈ B.offDiag, (U.filter (fun p => p ∈ line[ℝ, ab.1, ab.2])).card ≤ 2 := by
      intro ab hab
      rw [Finset.mem_offDiag] at hab
      exact hcap ab.1 hab.1 ab.2 hab.2.1 hab.2.2
    have h1 := Finset.sum_le_sum hle
    have hoff : B.offDiag.card = B.card * (B.card - 1) := by
      rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    simpa [Finset.sum_const, smul_eq_mul, hoff, Nat.mul_comm] using h1
  dsimp only [U] at hsum_low hswap hsum_up
  omega

/-- Tight-anchor case (`B.card ^ 2 ≤ 4 * T.card`), with `13 ≤ s`, `2 ≤ C`, `T.card ^ 2 ≤ 2 * s * |L₂(U)|`,
and `3 * T.card ≤ 2 * B.card * (B.card - 1)`. -/
def H1 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 2 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 4 * T.card →
    3 * T.card ≤ 2 * (B.card * (B.card - 1)) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    let U := T \ B
    T.card ^ 2 ≤ 2 * s * (linesWithPointsFor 2 (U : Set ℝ²)).ncard →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    4 * B.card < T.card → 3 * T.card ≤ 4 * U.card →
    4 ≤ B.card → 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard → False

/-- Large-anchor case (`4 * T.card < B.card ^ 2 ≤ C * T.card`), with `13 ≤ s`, `5 ≤ C`,
`T.card ^ 2 ≤ 2 * s * |L₂(U)|`, and `3 * T.card ≤ 2 * B.card * (B.card - 1)`. -/
def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 5 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 4 * T.card < B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
      3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
      ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    let U := T \ B
    T.card ^ 2 ≤ 2 * s * (linesWithPointsFor 2 (U : Set ℝ²)).ncard →
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 2) →
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    4 * B.card < T.card → 3 * T.card ≤ 4 * U.card →
    4 ≤ B.card → 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard → False

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1.H2 := by
  intro h1 h2 s C hs
  by_cases hs13 : 13 ≤ s
  · by_cases hC2 : 2 ≤ C
    · obtain ⟨N₁, hN₁⟩ := h1 s C hs13 hC2
      by_cases hC5 : 5 ≤ C
      · obtain ⟨N₂, hN₂⟩ := h2 s C hs13 hC5
        refine ⟨max (max N₁ N₂) (max 5 (4 * s ^ 2 * C + 1)), ?_⟩
        intro T B hT hnc hmel hBT hBC _ hclos h4T U _ h4U hcap hgen h4B h3T hB4 h1U
        have hT5 : 5 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
        have hTbig : 4 * s ^ 2 * C + 1 ≤ T.card :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
        have h2T : T.card ^ 2 ≤ s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
          h4T.trans (Nat.mul_le_mul_left s (hmel hT5))
        have h2U_ord := ordinary_lines_U_bound hBC hTbig h2T
        have h3TB := three_T_le_two_B_offDiag h3T hcap hgen
        by_cases hB4T : B.card ^ 2 ≤ 4 * T.card
        · exact hN₁ T B (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT)
            hnc hBT hB4T h3TB hclos h2U_ord h4U hcap hgen h4B h3T hB4 h1U
        · exact hN₂ T B (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
            hnc hBT (by omega) hBC hclos h2U_ord h4U hcap hgen h4B h3T hB4 h1U
      · refine ⟨max N₁ (max 5 (4 * s ^ 2 * C + 1)), ?_⟩
        intro T B hT hnc hmel hBT hBC _ hclos h4T U _ h4U hcap hgen h4B h3T hB4 h1U
        have hT5 : 5 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
        have hTbig : 4 * s ^ 2 * C + 1 ≤ T.card :=
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
        have h2T : T.card ^ 2 ≤ s * (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
          h4T.trans (Nat.mul_le_mul_left s (hmel hT5))
        have h2U_ord := ordinary_lines_U_bound hBC hTbig h2T
        have h3TB := three_T_le_two_B_offDiag h3T hcap hgen
        have hB4T : B.card ^ 2 ≤ 4 * T.card :=
          hBC.trans (Nat.mul_le_mul_right T.card (by omega))
        exact hN₁ T B (le_trans (le_max_left _ _) hT)
          hnc hBT hB4T h3TB hclos h2U_ord h4U hcap hgen h4B h3T hB4 h1U
    · refine ⟨5, ?_⟩
      intro T B hT _ _ _ hBC _ _ _ U _ _ hcap hgen _ h3T hB4 _
      have h3TB := three_T_le_two_B_offDiag h3T hcap hgen
      have hlt : B.card * (B.card - 1) < B.card ^ 2 := by
        have : B.card * (B.card - 1) + B.card = B.card ^ 2 := by
          have h1 : B.card * (B.card - 1) + B.card * 1 = B.card * ((B.card - 1) + 1) :=
            (Nat.mul_add _ _ _).symm
          rw [mul_one, Nat.sub_add_cancel (by omega), ← sq] at h1
          exact h1
        omega
      have hC1 : C ≤ 1 := by omega
      have hB_le : B.card ^ 2 ≤ T.card := by
        calc B.card ^ 2 ≤ C * T.card := hBC
          _ ≤ 1 * T.card := Nat.mul_le_mul_right _ hC1
          _ = T.card := one_mul _
      omega
  · refine ⟨5, ?_⟩
    intro T B hT _ _ _ _ _ _ h4T U _ _ _ _ _ _ _ _
    exact hs13 (thirteen_le_s hT h4T)

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1
