import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R3
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3_H1

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

private lemma od_lines_subset_image (k : ℕ) (S : Finset ℝ²) :
    linesWithPointsFor k (S : Set ℝ²) ⊆
      ↑((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])) := by
  intro L hL
  rcases hL.1 with ⟨p, hp, q, hq, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩)

private lemma od_line_eq_of_two {S : Set ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    {p q : ℝ²} (hpq : p ≠ q) (hp1 : p ∈ L1) (hq1 : q ∈ L1) (hp2 : p ∈ L2) (hq2 : q ∈ L2) :
    L1 = L2 := by
  rcases h1.1 with ⟨x1, _, y1, _, _, rfl⟩
  rcases h2.1 with ⟨x2, _, y2, _, _, rfl⟩
  have e1 : line[ℝ, p, q] = line[ℝ, x1, y1] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hq1 hpq
  have e2 : line[ℝ, p, q] = line[ℝ, x2, y2] := affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hq2 hpq
  exact e1.symm.trans e2

private lemma od_card_P {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hfour : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have hncard := hfour.2
  have hset : ((L : Set ℝ²) ∩ (S : Set ℝ²)) =
      ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext p
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Finset.coe_filter, Finset.mem_coe,
      Set.mem_setOf_eq, and_comm]
  rw [hset, Set.ncard_coe_finset] at hncard
  exact hncard

private lemma od_pair_bound (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * S.card - S.card := by
  let F : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hF12 : ∀ L ∈ A, (F L).card = 12 := fun L hL => by
    dsimp only [F]
    rw [Finset.offDiag_card _, od_card_P (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
    intro L1 hL1 L2 hL2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro pq hpq1 hpq2
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp hpq1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hpq2
    exact hne (od_line_eq_of_two (hA L1 (Finset.mem_coe.mp hL1))
      (hA L2 (Finset.mem_coe.mp hL2)) hpq_ne
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2)
  have hsub : A.biUnion F ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hm
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hbi : (A.biUnion F).card = 12 * A.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF12, Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    12 * A.card = (A.biUnion F).card := hbi.symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := Finset.offDiag_card S

private lemma od_lineSum (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = 4 * A.card := by
  rw [Finset.sum_congr rfl (fun L hL => od_card_P (hA L hL)), Finset.sum_const, smul_eq_mul, mul_comm]

private lemma od_incidence (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) ∧
    (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) := by
  constructor
  · rw [← od_lineSum S A hA]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  · intro p hp
    let F : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
    have hF3 : ∀ L ∈ A.filter (fun L => p ∈ L), (F L).card = 3 := by
      intro L hL
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
      have hpm : p ∈ S.filter (fun x => x ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
      dsimp only [F]
      rw [Finset.card_erase_of_mem hpm, od_card_P (hA L hLA)]
    have hdisj : ((A.filter (fun L => p ∈ L) : Finset _) :
        Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint F := by
      intro L1 hL1 L2 hL2 hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      obtain ⟨hqp, hq1'⟩ := Finset.mem_erase.mp hq1
      obtain ⟨_, hq2'⟩ := Finset.mem_erase.mp hq2
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hL1)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hL2)
      exact hne (od_line_eq_of_two (hA L1 h1.1) (hA L2 h2.1) (Ne.symm hqp) h1.2
        (Finset.mem_filter.mp hq1').2 h2.2 (Finset.mem_filter.mp hq2').2)
    have hsub : (A.filter (fun L => p ∈ L)).biUnion F ⊆ S.erase p := by
      intro q hq
      obtain ⟨L, _, hm⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hqp, hq'⟩ := Finset.mem_erase.mp hm
      exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hq').1⟩
    have hbi : ((A.filter (fun L => p ∈ L)).biUnion F).card =
        3 * (A.filter (fun L => p ∈ L)).card := by
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hF3, Finset.sum_const, smul_eq_mul,
        mul_comm]
    calc 3 * (A.filter (fun L => p ∈ L)).card
        = ((A.filter (fun L => p ∈ L)).biUnion F).card := hbi.symm
      _ ≤ (S.erase p).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hp

private lemma od_lines_finset (S : Finset ℝ²) :
    ∃ A : Finset (AffineSubspace ℝ ℝ²), (A : Set (AffineSubspace ℝ ℝ²)) =
      linesWithPointsFor 4 (S : Set ℝ²) := by
  refine ⟨((S ×ˢ S).image (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2])).filter
    (fun L => L ∈ linesWithPointsFor 4 (S : Set ℝ²)), ?_⟩
  ext L
  constructor
  · intro h
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp h)).2
  · intro h
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp (od_lines_subset_image 4 S h), h⟩)

private lemma od_t4_pair (U : Finset ℝ²) :
    12 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ U.card * U.card - U.card := by
  obtain ⟨A, hA⟩ := od_lines_finset U
  rw [← hA, Set.ncard_coe_finset]
  exact od_pair_bound U A (fun L hL => by rw [← hA]; exact Finset.mem_coe.mpr hL)

private lemma od_t4_le_sq (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ S.card ^ 2 := by
  have h := od_t4_pair S
  have h2 : S.card * S.card - S.card ≤ S.card ^ 2 := by rw [sq]; exact Nat.sub_le _ _
  omega

private lemma od_apex (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)) (hU : 0 < U.card)
    (hΔ : Δ ⊆ U.powersetCard 3) :
    ∃ v ∈ U, 3 * Δ.card ≤ U.card * (Δ.filter (fun s => v ∈ s)).card := by
  have hsum : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
    have h1 : ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
        ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    have h2 : ∑ s ∈ Δ, (U.filter (fun v => v ∈ s)).card = ∑ _s ∈ Δ, 3 := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hsU, hs3⟩ := Finset.mem_powersetCard.mp (hΔ hs)
      have : U.filter (fun v => v ∈ s) = s := by
        ext v
        simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hsU h, h⟩⟩
      rw [this, hs3]
    rw [h1, h2, Finset.sum_const, smul_eq_mul, mul_comm]
  by_contra hno
  push_neg at hno
  have hne : U.Nonempty := Finset.card_pos.mp hU
  have hlt : ∑ v ∈ U, U.card * (Δ.filter (fun s => v ∈ s)).card < ∑ _v ∈ U, 3 * Δ.card :=
    Finset.sum_lt_sum_of_nonempty hne hno
  rw [← Finset.mul_sum, hsum, Finset.sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-! Opus-D (@dogaozden): lines of a fixed direction x 1 - k * x 0 = const are disjoint. -/

private lemma od_lm_coord (p q : ℝ²) (t : ℝ) (l : Fin 2) :
    (AffineMap.lineMap p q t) l = p l + t * (q l - p l) := by
  simp [AffineMap.lineMap_apply] <;> ring

private lemma od_dir_mem_y (k : ℝ) {p q r : ℝ²} (hpq : p ≠ q)
    (h1 : q 1 - k * q 0 = p 1 - k * p 0) (h2 : r 1 - k * r 0 = p 1 - k * p 0) :
    r ∈ line[ℝ, p, q] := by
  have hq1 : q 1 - p 1 = k * (q 0 - p 0) := by linarith
  have hr1 : r 1 - p 1 = k * (r 0 - p 0) := by linarith
  have hd0 : q 0 - p 0 ≠ 0 := by
    intro h
    apply hpq
    have e0 : p 0 = q 0 := by linarith
    have e1 : p 1 = q 1 := by rw [h, mul_zero] at hq1; linarith
    ext l; fin_cases l
    all_goals first | simpa using e0 | simpa using e1
  set t := (r 0 - p 0) / (q 0 - p 0) with ht
  have htd : t * (q 0 - p 0) = r 0 - p 0 := by rw [ht]; field_simp
  have c0 : p 0 + t * (q 0 - p 0) = r 0 := by linarith
  have c1 : p 1 + t * (q 1 - p 1) = r 1 := by
    rw [hq1]
    have : t * (k * (q 0 - p 0)) = k * (r 0 - p 0) := by rw [← htd]; ring
    linarith
  have key : AffineMap.lineMap p q t = r := by
    ext l; rw [od_lm_coord]; fin_cases l
    all_goals first | simpa using c0 | simpa using c1
  rw [← key]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private lemma od_dir_val_y (k : ℝ) {p q r : ℝ²} (h1 : q 1 - k * q 0 = p 1 - k * p 0)
    (hr : r ∈ line[ℝ, p, q]) : r 1 - k * r 0 = p 1 - k * p 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [od_lm_coord, od_lm_coord]
  linear_combination t * h1

/-- Lines (each with exactly four points of S) through two distinct points with equal x 1 - k x 0
are pairwise disjoint on S, so 4 * #F ≤ #S. -/
private lemma od_dir_count_y (k : ℝ) (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - k * p 0 = q 1 - k * q 0) :
    4 * F.card ≤ S.card := by
  -- every L ∈ F is line[p,q] for its witnesses, and all its points share the direction value
  have hval : ∀ L ∈ F, ∃ c : ℝ, (∀ r ∈ L, r 1 - k * r 0 = c) ∧ ∀ r ∈ S, r 1 - k * r 0 = c → r ∈ L := by
    intro L hL
    obtain ⟨h4, p, hp, q, hq, hpL, hqL, hpq, hpqv⟩ := hF L hL
    rcases h4.1 with ⟨x, _, y, _, _, hxy⟩
    have hLe : L = line[ℝ, p, q] := by
      rw [← hxy] at hpL hqL ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm
    refine ⟨p 1 - k * p 0, ?_, ?_⟩
    · intro r hr; rw [hLe] at hr; exact od_dir_val_y k hpqv.symm hr
    · intro r _ hr; rw [hLe]; exact od_dir_mem_y k hpq hpqv.symm hr
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_filter] at hs hs'
    obtain ⟨c, hcL, hcS⟩ := hval L hL
    obtain ⟨c', hcL', _⟩ := hval L' hL'
    obtain ⟨h4', p, hp, q, hq, hpL', hqL', hpq, _⟩ := hF L' hL'
    have e1 : c = c' := by rw [← hcL s hs.2, hcL' s hs'.2]
    have hpL : p ∈ L := hcS p hp (by rw [hcL' p hpL', e1])
    have hqL : q ∈ L := hcS q hq (by rw [hcL' q hqL', e1])
    exact hne (od_line_eq_of_two (hF L hL).1 h4' hpq hpL hqL hpL' hqL')
  have hsum : ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card = 4 * F.card := by
    rw [Finset.sum_congr rfl (fun L hL => od_card_P (hF L hL).1), Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (F.biUnion (fun L => S.filter (fun p => p ∈ L))).card
      = ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsub : F.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
    intro s hs
    obtain ⟨L, _, hsL⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hsL).1
  rw [← hsum, ← hcard]
  exact Finset.card_le_card hsub

private lemma od_pair_eq_y {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S)
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : L = line[ℝ, a, b] := by
  rcases h.1 with ⟨x, _, y, _, _, hxy⟩
  rw [← hxy] at ha hb ⊢
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab).symm

private lemma od_dir_unique_y (k : ℝ) {S : Set ℝ²} {p : ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    (hp1 : p ∈ L1) (hp2 : p ∈ L2)
    (w1 : ∃ a ∈ S, ∃ b ∈ S, a ∈ L1 ∧ b ∈ L1 ∧ a ≠ b ∧ a 1 - k * a 0 = b 1 - k * b 0)
    (w2 : ∃ a ∈ S, ∃ b ∈ S, a ∈ L2 ∧ b ∈ L2 ∧ a ≠ b ∧ a 1 - k * a 0 = b 1 - k * b 0) :
    L1 = L2 := by
  obtain ⟨a, _, b, _, ha, hb, hab, hv⟩ := w1
  obtain ⟨c, _, d, _, hc, hd, hcd, hv'⟩ := w2
  have e1 := od_pair_eq_y h1 ha hb hab
  have e2 := od_pair_eq_y h2 hc hd hcd
  have vp1 : p 1 - k * p 0 = a 1 - k * a 0 := by
    rw [e1] at hp1; exact od_dir_val_y k hv.symm hp1
  have vp2 : p 1 - k * p 0 = c 1 - k * c 0 := by
    rw [e2] at hp2; exact od_dir_val_y k hv'.symm hp2
  have hc1 : c ∈ L1 := by rw [e1]; exact od_dir_mem_y k hab hv.symm (by linarith)
  have hd1 : d ∈ L1 := by rw [e1]; exact od_dir_mem_y k hab hv.symm (by linarith)
  exact od_line_eq_of_two h1 h2 hcd hc1 hd1 hc hd

private lemma od_eq_line_y {L : AffineSubspace ℝ ℝ²} {x y p q : ℝ²} (hline : line[ℝ, x, y] = L)
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  rw [← hline] at hp hq ⊢
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

/-- Lines through three points of S whose two points share x 1 - k x 0: disjoint on S. -/
private lemma od_dir3_y (k : ℝ) (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 - k * p 0 = q 1 - k * q 0) :
    3 * F.card ≤ S.card ∧ ∀ s ∈ S, (F.filter (fun L => s ∈ L)).card ≤ 1 := by
  have hval : ∀ L ∈ F, ∃ c : ℝ, (∀ r ∈ L, r 1 - k * r 0 = c) ∧ ∀ r ∈ S, r 1 - k * r 0 = c → r ∈ L := by
    intro L hL
    obtain ⟨⟨x, _, y, _, z, _, _, _, _, hline, _⟩, p, hp, q, hq, hpL, hqL, hpq, hpqv⟩ := hF L hL
    have hLe : L = line[ℝ, p, q] := od_eq_line_y hline hpL hqL hpq
    refine ⟨p 1 - k * p 0, ?_, ?_⟩
    · intro r hr; rw [hLe] at hr; exact od_dir_val_y k hpqv.symm hr
    · intro r _ hr; rw [hLe]; exact od_dir_mem_y k hpq hpqv.symm hr
  have hsame : ∀ L ∈ F, ∀ L' ∈ F, ∀ s ∈ S, s ∈ L → s ∈ L' → L = L' := by
    intro L hL L' hL' s _ hsL hsL'
    obtain ⟨c, hcL, hcS⟩ := hval L hL
    obtain ⟨c', hcL', _⟩ := hval L' hL'
    obtain ⟨⟨x', _, y', _, _, _, _, _, _, hline', _⟩, p, hp, q, hq, hpL', hqL', hpq, _⟩ := hF L' hL'
    obtain ⟨⟨x, _, y, _, _, _, _, _, _, hline, _⟩, -⟩ := hF L hL
    have e1 : c = c' := by rw [← hcL s hsL, hcL' s hsL']
    have hpL : p ∈ L := hcS p hp (by rw [hcL' p hpL', e1])
    have hqL : q ∈ L := hcS q hq (by rw [hcL' q hqL', e1])
    rw [od_eq_line_y hline hpL hqL hpq, od_eq_line_y hline' hpL' hqL' hpq]
  have h3 : ∀ L ∈ F, 3 ≤ (S.filter (fun p => p ∈ L)).card := by
    intro L hL
    obtain ⟨⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hline, hzL⟩, -⟩ := hF L hL
    have hxL : x ∈ L := by
      rw [← hline]
      first
      | exact left_mem_affineSpan_pair ℝ _ _
      | exact left_mem_affineSpan_pair _ _ _
    have hyL : y ∈ L := by
      rw [← hline]
      first
      | exact right_mem_affineSpan_pair ℝ _ _
      | exact right_mem_affineSpan_pair _ _ _
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun p => p ∈ L) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hy, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hz, hzL⟩
    have hc3 : ({x, y, z} : Finset ℝ²).card = 3 :=
      Finset.card_eq_three.mpr ⟨x, y, z, hxy, fun h => hzx h.symm, fun h => hzy h.symm, rfl⟩
    rw [← hc3]; exact Finset.card_le_card hsub
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_filter] at hs hs'
    exact hne (hsame L hL L' hL' s hs.1 hs.2 hs'.2)
  have hcard : (F.biUnion (fun L => S.filter (fun p => p ∈ L))).card
      = ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsub : F.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
    intro s hs
    obtain ⟨L, _, hsL⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hsL).1
  have hsum : 3 * F.card ≤ ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card := by
    calc 3 * F.card = ∑ _L ∈ F, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card := Finset.sum_le_sum h3
  refine ⟨le_trans hsum (hcard ▸ Finset.card_le_card hsub), ?_⟩
  intro s hs
  apply Finset.card_le_one.mpr
  intro L1 h1 L2 h2
  rw [Finset.mem_filter] at h1 h2
  exact hsame L1 h1.1 L2 h2.1 s hs h1.2 h2.2

/-! Opus-D (@dogaozden): lines of a fixed direction x 0 - k * x 1 = const are disjoint. -/

private lemma od_lm_coord_x (p q : ℝ²) (t : ℝ) (l : Fin 2) :
    (AffineMap.lineMap p q t) l = p l + t * (q l - p l) := by
  simp [AffineMap.lineMap_apply] <;> ring

private lemma od_dir_mem_x (k : ℝ) {p q r : ℝ²} (hpq : p ≠ q)
    (h1 : q 0 - k * q 1 = p 0 - k * p 1) (h2 : r 0 - k * r 1 = p 0 - k * p 1) :
    r ∈ line[ℝ, p, q] := by
  have hq1 : q 0 - p 0 = k * (q 1 - p 1) := by linarith
  have hr1 : r 0 - p 0 = k * (r 1 - p 1) := by linarith
  have hd0 : q 1 - p 1 ≠ 0 := by
    intro h
    apply hpq
    have e0 : p 1 = q 1 := by linarith
    have e1 : p 0 = q 0 := by rw [h, mul_zero] at hq1; linarith
    ext l; fin_cases l
    all_goals first | simpa using e0 | simpa using e1
  set t := (r 1 - p 1) / (q 1 - p 1) with ht
  have htd : t * (q 1 - p 1) = r 1 - p 1 := by rw [ht]; field_simp
  have c0 : p 1 + t * (q 1 - p 1) = r 1 := by linarith
  have c1 : p 0 + t * (q 0 - p 0) = r 0 := by
    rw [hq1]
    have : t * (k * (q 1 - p 1)) = k * (r 1 - p 1) := by rw [← htd]; ring
    linarith
  have key : AffineMap.lineMap p q t = r := by
    ext l; rw [od_lm_coord_x]; fin_cases l
    all_goals first | simpa using c0 | simpa using c1
  rw [← key]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

private lemma od_dir_val_x (k : ℝ) {p q r : ℝ²} (h1 : q 0 - k * q 1 = p 0 - k * p 1)
    (hr : r ∈ line[ℝ, p, q]) : r 0 - k * r 1 = p 0 - k * p 1 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  rw [od_lm_coord_x, od_lm_coord_x]
  linear_combination t * h1

/-- Lines (each with exactly four points of S) through two distinct points with equal x 0 - k x 1
are pairwise disjoint on S, so 4 * #F ≤ #S. -/
private lemma od_dir_count_x (k : ℝ) (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - k * p 1 = q 0 - k * q 1) :
    4 * F.card ≤ S.card := by
  -- every L ∈ F is line[p,q] for its witnesses, and all its points share the direction value
  have hval : ∀ L ∈ F, ∃ c : ℝ, (∀ r ∈ L, r 0 - k * r 1 = c) ∧ ∀ r ∈ S, r 0 - k * r 1 = c → r ∈ L := by
    intro L hL
    obtain ⟨h4, p, hp, q, hq, hpL, hqL, hpq, hpqv⟩ := hF L hL
    rcases h4.1 with ⟨x, _, y, _, _, hxy⟩
    have hLe : L = line[ℝ, p, q] := by
      rw [← hxy] at hpL hqL ⊢
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hqL hpq).symm
    refine ⟨p 0 - k * p 1, ?_, ?_⟩
    · intro r hr; rw [hLe] at hr; exact od_dir_val_x k hpqv.symm hr
    · intro r _ hr; rw [hLe]; exact od_dir_mem_x k hpq hpqv.symm hr
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_filter] at hs hs'
    obtain ⟨c, hcL, hcS⟩ := hval L hL
    obtain ⟨c', hcL', _⟩ := hval L' hL'
    obtain ⟨h4', p, hp, q, hq, hpL', hqL', hpq, _⟩ := hF L' hL'
    have e1 : c = c' := by rw [← hcL s hs.2, hcL' s hs'.2]
    have hpL : p ∈ L := hcS p hp (by rw [hcL' p hpL', e1])
    have hqL : q ∈ L := hcS q hq (by rw [hcL' q hqL', e1])
    exact hne (od_line_eq_of_two (hF L hL).1 h4' hpq hpL hqL hpL' hqL')
  have hsum : ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card = 4 * F.card := by
    rw [Finset.sum_congr rfl (fun L hL => od_card_P (hF L hL).1), Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (F.biUnion (fun L => S.filter (fun p => p ∈ L))).card
      = ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsub : F.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
    intro s hs
    obtain ⟨L, _, hsL⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hsL).1
  rw [← hsum, ← hcard]
  exact Finset.card_le_card hsub

private lemma od_pair_eq_x {S : Set ℝ²} {L : AffineSubspace ℝ ℝ²} (h : L ∈ linesWithPointsFor 4 S)
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : L = line[ℝ, a, b] := by
  rcases h.1 with ⟨x, _, y, _, _, hxy⟩
  rw [← hxy] at ha hb ⊢
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hab).symm

private lemma od_dir_unique_x (k : ℝ) {S : Set ℝ²} {p : ℝ²} {L1 L2 : AffineSubspace ℝ ℝ²}
    (h1 : L1 ∈ linesWithPointsFor 4 S) (h2 : L2 ∈ linesWithPointsFor 4 S)
    (hp1 : p ∈ L1) (hp2 : p ∈ L2)
    (w1 : ∃ a ∈ S, ∃ b ∈ S, a ∈ L1 ∧ b ∈ L1 ∧ a ≠ b ∧ a 0 - k * a 1 = b 0 - k * b 1)
    (w2 : ∃ a ∈ S, ∃ b ∈ S, a ∈ L2 ∧ b ∈ L2 ∧ a ≠ b ∧ a 0 - k * a 1 = b 0 - k * b 1) :
    L1 = L2 := by
  obtain ⟨a, _, b, _, ha, hb, hab, hv⟩ := w1
  obtain ⟨c, _, d, _, hc, hd, hcd, hv'⟩ := w2
  have e1 := od_pair_eq_x h1 ha hb hab
  have e2 := od_pair_eq_x h2 hc hd hcd
  have vp1 : p 0 - k * p 1 = a 0 - k * a 1 := by
    rw [e1] at hp1; exact od_dir_val_x k hv.symm hp1
  have vp2 : p 0 - k * p 1 = c 0 - k * c 1 := by
    rw [e2] at hp2; exact od_dir_val_x k hv'.symm hp2
  have hc1 : c ∈ L1 := by rw [e1]; exact od_dir_mem_x k hab hv.symm (by linarith)
  have hd1 : d ∈ L1 := by rw [e1]; exact od_dir_mem_x k hab hv.symm (by linarith)
  exact od_line_eq_of_two h1 h2 hcd hc1 hd1 hc hd

private lemma od_eq_line_x {L : AffineSubspace ℝ ℝ²} {x y p q : ℝ²} (hline : line[ℝ, x, y] = L)
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) : L = line[ℝ, p, q] := by
  rw [← hline] at hp hq ⊢
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq).symm

/-- Lines through three points of S whose two points share x 0 - k x 1: disjoint on S. -/
private lemma od_dir3_x (k : ℝ) (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, (∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) ∧
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 - k * p 1 = q 0 - k * q 1) :
    3 * F.card ≤ S.card ∧ ∀ s ∈ S, (F.filter (fun L => s ∈ L)).card ≤ 1 := by
  have hval : ∀ L ∈ F, ∃ c : ℝ, (∀ r ∈ L, r 0 - k * r 1 = c) ∧ ∀ r ∈ S, r 0 - k * r 1 = c → r ∈ L := by
    intro L hL
    obtain ⟨⟨x, _, y, _, z, _, _, _, _, hline, _⟩, p, hp, q, hq, hpL, hqL, hpq, hpqv⟩ := hF L hL
    have hLe : L = line[ℝ, p, q] := od_eq_line_x hline hpL hqL hpq
    refine ⟨p 0 - k * p 1, ?_, ?_⟩
    · intro r hr; rw [hLe] at hr; exact od_dir_val_x k hpqv.symm hr
    · intro r _ hr; rw [hLe]; exact od_dir_mem_x k hpq hpqv.symm hr
  have hsame : ∀ L ∈ F, ∀ L' ∈ F, ∀ s ∈ S, s ∈ L → s ∈ L' → L = L' := by
    intro L hL L' hL' s _ hsL hsL'
    obtain ⟨c, hcL, hcS⟩ := hval L hL
    obtain ⟨c', hcL', _⟩ := hval L' hL'
    obtain ⟨⟨x', _, y', _, _, _, _, _, _, hline', _⟩, p, hp, q, hq, hpL', hqL', hpq, _⟩ := hF L' hL'
    obtain ⟨⟨x, _, y, _, _, _, _, _, _, hline, _⟩, -⟩ := hF L hL
    have e1 : c = c' := by rw [← hcL s hsL, hcL' s hsL']
    have hpL : p ∈ L := hcS p hp (by rw [hcL' p hpL', e1])
    have hqL : q ∈ L := hcS q hq (by rw [hcL' q hqL', e1])
    rw [od_eq_line_x hline hpL hqL hpq, od_eq_line_x hline' hpL' hqL' hpq]
  have h3 : ∀ L ∈ F, 3 ≤ (S.filter (fun p => p ∈ L)).card := by
    intro L hL
    obtain ⟨⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hline, hzL⟩, -⟩ := hF L hL
    have hxL : x ∈ L := by
      rw [← hline]
      first
      | exact left_mem_affineSpan_pair ℝ _ _
      | exact left_mem_affineSpan_pair _ _ _
    have hyL : y ∈ L := by
      rw [← hline]
      first
      | exact right_mem_affineSpan_pair ℝ _ _
      | exact right_mem_affineSpan_pair _ _ _
    have hsub : ({x, y, z} : Finset ℝ²) ⊆ S.filter (fun p => p ∈ L) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx, hxL⟩
      · exact Finset.mem_filter.mpr ⟨hy, hyL⟩
      · exact Finset.mem_filter.mpr ⟨hz, hzL⟩
    have hc3 : ({x, y, z} : Finset ℝ²).card = 3 :=
      Finset.card_eq_three.mpr ⟨x, y, z, hxy, fun h => hzx h.symm, fun h => hzy h.symm, rfl⟩
    rw [← hc3]; exact Finset.card_le_card hsub
  have hdisj : ∀ L ∈ F, ∀ L' ∈ F, L ≠ L' → Disjoint (S.filter (fun p => p ∈ L)) (S.filter (fun p => p ∈ L')) := by
    intro L hL L' hL' hne
    rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_filter] at hs hs'
    exact hne (hsame L hL L' hL' s hs.1 hs.2 hs'.2)
  have hcard : (F.biUnion (fun L => S.filter (fun p => p ∈ L))).card
      = ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card :=
    Finset.card_biUnion (fun L hL L' hL' hne => hdisj L hL L' hL' hne)
  have hsub : F.biUnion (fun L => S.filter (fun p => p ∈ L)) ⊆ S := by
    intro s hs
    obtain ⟨L, _, hsL⟩ := Finset.mem_biUnion.mp hs
    exact (Finset.mem_filter.mp hsL).1
  have hsum : 3 * F.card ≤ ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card := by
    calc 3 * F.card = ∑ _L ∈ F, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ F, (S.filter (fun p => p ∈ L)).card := Finset.sum_le_sum h3
  refine ⟨le_trans hsum (hcard ▸ Finset.card_le_card hsub), ?_⟩
  intro s hs
  apply Finset.card_le_one.mpr
  intro L1 h1 L2 h2
  rw [Finset.mem_filter] at h1 h2
  exact hsame L1 h1.1 L2 h2.1 s hs h1.2 h2.2

theorem leaf : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1
  intro T A hA
  constructor
  · exact od_dir_count_x 0 T (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 0 = q 0))
      (fun L hL => by
        obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, he⟩ := Finset.mem_filter.mp hL
        exact ⟨hA L hLA, p, hp, q, hq, hpL, hqL, hpq, by rw [he]; ring⟩)
  · exact od_dir_count_y 0 T (A.filter (fun L => ∃ p ∈ T, ∃ q ∈ T, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ p 1 = q 1))
      (fun L hL => by
        obtain ⟨hLA, p, hp, q, hq, hpL, hqL, hpq, he⟩ := Finset.mem_filter.mp hL
        exact ⟨hA L hLA, p, hp, q, hq, hpL, hqL, hpq, by rw [he]; ring⟩)

end ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3.H1 := ODStep_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R3_H1.leaf
